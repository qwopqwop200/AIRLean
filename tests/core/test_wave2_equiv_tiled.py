"""Wave 2D: Equivalence proofs for naive-vs-tiled kernels (differing `tgAllocs` / buffer
allocation IDs) and `--uncompared` scratch buffers."""

from __future__ import annotations

import json
import subprocess
from pathlib import Path

from airlean.checks import prove
from airlean.lean import exe as leanexe


def _write(tmp_path: Path, name: str, text: str) -> Path:
    p = tmp_path / name
    p.write_text(text)
    return p


def _run_prove_check(
    spec_path: Path,
    src1: Path,
    src2: Path,
    *,
    kernel2: str | None = None,
    uncompared: list[str] | None = None,
    timeout: int = 30,
) -> dict:
    exe = prove.require()
    ll1 = prove.air_of(src1)
    ll2 = prove.air_of(src2)
    args = [
        exe,
        str(spec_path),
        str(ll1),
        "--equiv",
        str(ll2),
        "--cadical",
        leanexe.cadical(),
        "--timeout",
        str(timeout),
        "--samples",
        "8",
        "--seed",
        "1",
    ]
    if kernel2 is not None:
        args += ["--kernel2", kernel2]
    for name in uncompared or []:
        args += ["--uncompared", name]
    proc = subprocess.run(args, capture_output=True, text=True, timeout=60, check=False)
    assert proc.returncode == 0, f"proveCheck exit {proc.returncode}: stdout={proc.stdout!r} stderr={proc.stderr!r}"
    return json.loads(proc.stdout)


# Separate modules so the naive module has zero threadgroup globals (`tgAllocs = #[]`)
# while the tiled module has threadgroup allocations and shifted buffer allocation IDs.
NAIVE_SCALE_METAL = """
#include <metal_stdlib>
using namespace metal;

kernel void scale_naive(
    device const float* a [[buffer(0)]],
    device float* out [[buffer(1)]],
    uint tid [[thread_position_in_grid]]) {
  out[tid] = a[tid] * 2.0f;
}
"""

TILED_SCALE_METAL = """
#include <metal_stdlib>
using namespace metal;

kernel void scale_tiled_static(
    device const float* a [[buffer(0)]],
    device float* out [[buffer(1)]],
    uint tid [[thread_position_in_grid]],
    uint lid [[thread_position_in_threadgroup]]) {
  threadgroup float tile[4];
  tile[lid] = a[tid];
  threadgroup_barrier(mem_flags::mem_threadgroup);
  out[tid] = tile[lid] * 2.0f;
}

kernel void scale_tiled_dynamic(
    device const float* a [[buffer(0)]],
    device float* out [[buffer(1)]],
    threadgroup float* tile [[threadgroup(0)]],
    uint tid [[thread_position_in_grid]],
    uint lid [[thread_position_in_threadgroup]]) {
  tile[lid] = a[tid];
  threadgroup_barrier(mem_flags::mem_threadgroup);
  out[tid] = tile[lid] * 2.0f;
}

kernel void scale_tiled_wrong_idx(
    device const float* a [[buffer(0)]],
    device float* out [[buffer(1)]],
    uint tid [[thread_position_in_grid]],
    uint lid [[thread_position_in_threadgroup]]) {
  threadgroup float tile[4];
  tile[lid] = a[tid];
  threadgroup_barrier(mem_flags::mem_threadgroup);
  out[tid] = tile[(lid + 1u) & 3u] * 2.0f;
}
"""

SHIFT_NAIVE_METAL = """
#include <metal_stdlib>
using namespace metal;

kernel void shift_naive(
    device const uint* a [[buffer(0)]],
    device uint* out [[buffer(1)]],
    uint tid [[thread_position_in_grid]],
    uint lid [[thread_position_in_threadgroup]]) {
  uint base = tid - lid;
  out[tid] = a[base + ((lid + 1u) & 3u)];
}
"""

SHIFT_TILED_METAL = """
#include <metal_stdlib>
using namespace metal;

kernel void shift_tiled_ok(
    device const uint* a [[buffer(0)]],
    device uint* out [[buffer(1)]],
    uint tid [[thread_position_in_grid]],
    uint lid [[thread_position_in_threadgroup]]) {
  threadgroup uint tile[4];
  tile[lid] = a[tid];
  threadgroup_barrier(mem_flags::mem_threadgroup);
  out[tid] = tile[(lid + 1u) & 3u];
}

kernel void shift_tiled_no_barrier(
    device const uint* a [[buffer(0)]],
    device uint* out [[buffer(1)]],
    uint tid [[thread_position_in_grid]],
    uint lid [[thread_position_in_threadgroup]]) {
  threadgroup uint tile[4];
  tile[lid] = a[tid];
  out[tid] = tile[(lid + 1u) & 3u];
}
"""

SCRATCH_METAL = """
#include <metal_stdlib>
using namespace metal;

kernel void with_scratch_v1(
    device const uint* a [[buffer(0)]],
    device uint* out [[buffer(1)]],
    device uint* scratch [[buffer(2)]],
    uint tid [[thread_position_in_grid]]) {
  uint tmp = a[tid] + 1u;
  scratch[tid] = tmp;
  out[tid] = tmp * 2u;
}

kernel void with_scratch_v2(
    device const uint* a [[buffer(0)]],
    device uint* out [[buffer(1)]],
    device uint* scratch [[buffer(2)]],
    uint tid [[thread_position_in_grid]]) {
  scratch[tid] = a[tid] ^ 0xdeadbeefu;
  out[tid] = (a[tid] << 1u) + 2u;
}

kernel void with_scratch_buggy(
    device const uint* a [[buffer(0)]],
    device uint* out [[buffer(1)]],
    device uint* scratch [[buffer(2)]],
    uint tid [[thread_position_in_grid]]) {
  scratch[tid] = a[tid] ^ 0xdeadbeefu;
  out[tid] = (a[tid] << 1u) + 1u;
}
"""


def test_naive_vs_tiled_static_tg_proved(tmp_path):
    """Naive float kernel (no tgmem) vs static threadgroup-staged tiled kernel -> proved."""
    src_naive = _write(tmp_path, "scale_naive.metal", NAIVE_SCALE_METAL)
    src_tiled = _write(tmp_path, "scale_tiled.metal", TILED_SCALE_METAL)
    spec = (
        prove.SpecBuilder("scale_naive")
        .grid(8)
        .threadgroup(4)
        .buf("a", 0, "f32", 8)
        .buf("out", 1, "f32", 8)
    )
    r = spec.prove_equiv(src_naive, src_tiled, kernel2="scale_tiled_static")
    assert r["status"] == "proved", r


def test_naive_vs_tiled_dynamic_tg_proved(tmp_path):
    """Naive float kernel (no tgmem arg) vs dynamic `[[threadgroup(0)]]` tiled kernel -> proved."""
    src_naive = _write(tmp_path, "scale_naive.metal", NAIVE_SCALE_METAL)
    src_tiled = _write(tmp_path, "scale_tiled.metal", TILED_SCALE_METAL)
    spec = (
        prove.SpecBuilder("scale_naive")
        .grid(8)
        .threadgroup(4)
        .tgmem(0, 16)
        .buf("a", 0, "f32", 8)
        .buf("out", 1, "f32", 8)
    )
    r = spec.prove_equiv(src_naive, src_tiled, kernel2="scale_tiled_dynamic")
    assert r["status"] == "proved", r


def test_naive_vs_buggy_tiled_wrong_index_refuted(tmp_path):
    """Buggy tiled kernel with wrong tile index vs naive kernel -> refuted with equiv-mismatch."""
    src_naive = _write(tmp_path, "scale_naive.metal", NAIVE_SCALE_METAL)
    src_tiled = _write(tmp_path, "scale_tiled.metal", TILED_SCALE_METAL)
    spec = (
        prove.SpecBuilder("scale_naive")
        .grid(8)
        .threadgroup(4)
        .buf("a", 0, "f32", 8)
        .buf("out", 1, "f32", 8)
    )
    r = spec.prove_equiv(src_naive, src_tiled, kernel2="scale_tiled_wrong_idx")
    assert r["status"] == "refuted", r
    cex = r["counterexample"]
    assert cex["kind"] == "equiv-mismatch", cex
    assert cex["diff_buffers"] == ["out"], cex


def test_naive_vs_tiled_barrier_pair(tmp_path):
    """Buggy/fixed pair: missing barrier in tiled shift is refuted; adding barrier proves equiv."""
    src_naive = _write(tmp_path, "shift_naive.metal", SHIFT_NAIVE_METAL)
    src_tiled = _write(tmp_path, "shift_tiled.metal", SHIFT_TILED_METAL)
    spec = (
        prove.SpecBuilder("shift_naive")
        .grid(8)
        .threadgroup(4)
        .buf("a", 0, "u32", 8)
        .buf("out", 1, "u32", 8)
    )
    r_ok = spec.prove_equiv(src_naive, src_tiled, kernel2="shift_tiled_ok")
    assert r_ok["status"] == "proved", r_ok

    r_bad = spec.prove_equiv(src_naive, src_tiled, kernel2="shift_tiled_no_barrier")
    assert r_bad["status"] in ("refuted", "unknown"), r_bad
    assert r_bad["status"] != "proved", r_bad
    if r_bad["status"] == "refuted":
        assert r_bad["counterexample"]["kind"] in ("fault", "equiv-mismatch"), r_bad
    else:
        assert "threadgroup memory" in r_bad.get("reason", "") or "race" in r_bad.get("reason", ""), r_bad


def test_uncompared_scratch_buffer(tmp_path):
    """Differing scratch buffer fails without `--uncompared scratch` and proves with it;
    output bugs are still caught even when scratch is uncompared."""
    src = _write(tmp_path, "scratch.metal", SCRATCH_METAL)
    spec_path = _write(
        tmp_path,
        "scratch.spec",
        "kernel with_scratch_v1\n"
        "grid 4\n"
        "threadgroup 4\n"
        "buffer 0 a u32[4]\n"
        "buffer 1 out u32[4]\n"
        "buffer 2 scratch u32[4]\n",
    )

    # Without --uncompared scratch: refuted due to scratch mismatch.
    r_strict = _run_prove_check(spec_path, src, src, kernel2="with_scratch_v2")
    assert r_strict["status"] == "refuted", r_strict
    assert r_strict["counterexample"]["kind"] == "equiv-mismatch", r_strict
    assert r_strict["counterexample"]["diff_buffers"] == ["scratch"], r_strict

    # With --uncompared scratch: proved!
    r_uncomp = _run_prove_check(
        spec_path,
        src,
        src,
        kernel2="with_scratch_v2",
        uncompared=["scratch"],
    )
    assert r_uncomp["status"] == "proved", r_uncomp
    assert r_uncomp["uncompared"] == ["scratch"], r_uncomp

    # Buggy output with --uncompared scratch: still refuted on `out` (and not `scratch`).
    r_bug = _run_prove_check(
        spec_path,
        src,
        src,
        kernel2="with_scratch_buggy",
        uncompared=["scratch"],
    )
    assert r_bug["status"] == "refuted", r_bug
    assert r_bug["counterexample"]["kind"] == "equiv-mismatch", r_bug
    assert r_bug["counterexample"]["diff_buffers"] == ["out"], r_bug

    # Unknown buffer name in --uncompared fails closed with error.
    r_err = _run_prove_check(
        spec_path,
        src,
        src,
        kernel2="with_scratch_v2",
        uncompared=["does_not_exist"],
    )
    assert r_err["status"] == "error", r_err
