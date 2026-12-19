"""Tests for 8-18: Stage C symbolic integer intrinsics (A18) and prove-mode AIR intrinsics (A19).

Every new intrinsic has a buggy/fixed (or proved/refuted) pair verified end-to-end through the
Lean executables (`symbcheck` and `proveCheck`).
"""
from __future__ import annotations

from pathlib import Path

import numpy as np
import pytest

from airlean import prove
from airlean.air.compile import compile_metal
from airlean.dispatch import DEFINITE, BufferBinding, BytesBinding, Dispatch
from airlean.symb import check_all_threads

pytestmark = [pytest.mark.lean, pytest.mark.toolchain]

SYMB_SRC = """
#include <metal_stdlib>
using namespace metal;

// addsat: buggy writes out[addsat(tid, 1u)] when tid == n - 1 -> OOB write at index n
kernel void add_sat_bug(device uint* out [[buffer(0)]], constant uint& n [[buffer(1)]],
                        uint tid [[thread_position_in_grid]]) {
  uint idx = addsat(tid, 1u);
  if (tid < n) out[idx] = tid;
}

kernel void add_sat_ok(device uint* out [[buffer(0)]], constant uint& n [[buffer(1)]],
                       uint tid [[thread_position_in_grid]]) {
  uint idx = addsat(tid, 1u);
  if (idx < n) out[idx] = tid;
}

// subsat: buggy writes out[subsat(tid, 1u) + 2u] for tid == n - 1 -> OOB at n
kernel void sub_sat_bug(device uint* out [[buffer(0)]], constant uint& n [[buffer(1)]],
                        uint tid [[thread_position_in_grid]]) {
  uint idx = subsat(tid, 1u) + 2u;
  if (tid < n) out[idx] = tid;
}

kernel void sub_sat_ok(device uint* out [[buffer(0)]], constant uint& n [[buffer(1)]],
                       uint tid [[thread_position_in_grid]]) {
  uint idx = subsat(tid, 1u);
  if (tid < n) out[idx] = tid;
}

// hadd: hadd(tid, tid) == tid; buggy adds 1 -> OOB at tid == n - 1
kernel void hadd_bug(device uint* out [[buffer(0)]], constant uint& n [[buffer(1)]],
                     uint tid [[thread_position_in_grid]]) {
  uint idx = hadd(tid, tid) + 1u;
  if (tid < n) out[idx] = tid;
}

kernel void hadd_ok(device uint* out [[buffer(0)]], constant uint& n [[buffer(1)]],
                    uint tid [[thread_position_in_grid]]) {
  uint idx = hadd(tid, tid);
  if (tid < n) out[idx] = tid;
}

// rotate: rotate(tid, 0u) == tid; buggy writes out[rotate(tid, 0u) + 1u]
kernel void rotate_bug(device uint* out [[buffer(0)]], constant uint& n [[buffer(1)]],
                       uint tid [[thread_position_in_grid]]) {
  uint idx = rotate(tid, 0u) + 1u;
  if (tid < n) out[idx] = tid;
}

kernel void rotate_ok(device uint* out [[buffer(0)]], constant uint& n [[buffer(1)]],
                      uint tid [[thread_position_in_grid]]) {
  uint idx = rotate(tid, 0u);
  if (tid < n) out[idx] = tid;
}

// mul24: mul24(tid, 2u) reaches 2*(n-1) >= n -> OOB
kernel void mul24_bug(device uint* out [[buffer(0)]], constant uint& n [[buffer(1)]],
                      uint tid [[thread_position_in_grid]]) {
  uint idx = mul24(tid, 2u);
  if (tid < n) out[idx] = tid;
}

kernel void mul24_ok(device uint* out [[buffer(0)]], constant uint& n [[buffer(1)]],
                     uint tid [[thread_position_in_grid]]) {
  uint idx = mul24(tid, 1u);
  if (tid < n) out[idx] = tid;
}
"""

PROVE_SRC = """
#include <metal_stdlib>
using namespace metal;

kernel void clamp_ok(device const uint* a [[buffer(0)]], device uint* out [[buffer(1)]],
                     uint i [[thread_position_in_grid]]) {
  uint idx = clamp(i, 0u, 15u);
  out[i] = a[idx];
}

kernel void clamp_bug(device const uint* a [[buffer(0)]], device uint* out [[buffer(1)]],
                      uint i [[thread_position_in_grid]]) {
  uint idx = clamp(i, 0u, 31u);
  out[i] = a[idx];
}

kernel void minmax3_ok(device const uint* a [[buffer(0)]], device const uint* b [[buffer(1)]],
                       device const uint* c [[buffer(2)]], device uint* out [[buffer(3)]],
                       uint i [[thread_position_in_grid]]) {
  out[i] = min3(max3(a[i], b[i], c[i]), 100u, 200u);
}

kernel void abs_diff_ok(device const uint* a [[buffer(0)]], device const uint* b [[buffer(1)]],
                        device uint* out [[buffer(2)]], uint i [[thread_position_in_grid]]) {
  out[i] = absdiff(a[i], b[i]);
}

kernel void abs_signed_ok(device const int* a [[buffer(0)]], device int* out [[buffer(1)]],
                          uint i [[thread_position_in_grid]]) {
  out[i] = abs(a[i]);
}

kernel void expect_ok(device const uint* a [[buffer(0)]], device uint* out [[buffer(1)]],
                      uint i [[thread_position_in_grid]]) {
  if (__builtin_expect(i < 16u, 1)) {
    out[i] = a[i];
  } else {
    out[i] = 0u;
  }
}
"""


def _disp(kernel: str, n: int) -> Dispatch:
    out_bytes = np.zeros(n, np.uint32).tobytes()
    return Dispatch(
        kernel=kernel,
        dispatch_kind="threadgroups",
        grid=(n // 32, 1, 1),
        threads_per_threadgroup=(32, 1, 1),
        buffers=[BufferBinding(0, len(out_bytes), data=out_bytes, data_valid=True)],
        bytes_args=[BytesBinding(1, np.uint32(n).tobytes())],
    )


@pytest.mark.parametrize("family", ["add_sat", "sub_sat", "hadd", "rotate", "mul24"])
def test_stage_c_symbolic_intrinsics_bug_and_fix(tmp_path: Path, family: str):
    src = tmp_path / "symb_intr.metal"
    src.write_text(SYMB_SRC)
    ll = str(compile_metal(src))

    r_bug = check_all_threads(ll, _disp(f"{family}_bug", 64), use_cache=False)
    assert r_bug.verdict == "violation-confirmed", (family, r_bug.verdict, r_bug.findings)
    defs = [f for f in r_bug.findings if f.tier == DEFINITE]
    assert defs and defs[0].kind == "oob-write"
    assert defs[0].details["symbcheck"].startswith("valid")

    r_ok = check_all_threads(ll, _disp(f"{family}_ok", 64), use_cache=False)
    assert r_ok.verdict == "safe-for-this-launch", (family, r_ok.verdict, r_ok.findings)
    assert r_ok.findings == []


def _prove(tmp_path: Path, src: Path, spec_text: str) -> dict:
    sp = tmp_path / "k.spec"
    sp.write_text(spec_text)
    return prove.prove(src, sp)


def test_prove_clamp_pair(tmp_path: Path):
    prove.require()
    src = tmp_path / "prove_intr.metal"
    src.write_text(PROVE_SRC)

    r_ok = _prove(
        tmp_path,
        src,
        "kernel clamp_ok\ngrid 32\nthreadgroup 32\n"
        "buffer 0 a u32[16]\nbuffer 1 out u32[32]\n"
        "ensure for i in 0..32: out[i] == a[i < 15 ? i : 15]\n",
    )
    assert r_ok["status"] == "proved", r_ok

    r_bug = _prove(
        tmp_path,
        src,
        "kernel clamp_bug\ngrid 32\nthreadgroup 32\n"
        "buffer 0 a u32[16]\nbuffer 1 out u32[32]\n"
        "ensure for i in 0..32: out[i] == a[i < 15 ? i : 15]\n",
    )
    assert r_bug["status"] == "refuted", r_bug
    assert r_bug["counterexample"]["kind"] == "fault"


def test_prove_minmax3_abs_absdiff_expect(tmp_path: Path):
    prove.require()
    src = tmp_path / "prove_intr.metal"
    src.write_text(PROVE_SRC)

    r_mm3 = _prove(
        tmp_path,
        src,
        "kernel minmax3_ok\ngrid 16\nthreadgroup 16\n"
        "buffer 0 a u32[16]\nbuffer 1 b u32[16]\nbuffer 2 c u32[16]\nbuffer 3 out u32[16]\n"
        "ensure for i in 0..16: out[i] <= 100\n",
    )
    assert r_mm3["status"] == "proved", r_mm3

    r_mm3_bad = _prove(
        tmp_path,
        src,
        "kernel minmax3_ok\ngrid 16\nthreadgroup 16\n"
        "buffer 0 a u32[16]\nbuffer 1 b u32[16]\nbuffer 2 c u32[16]\nbuffer 3 out u32[16]\n"
        "ensure for i in 0..16: out[i] < 100\n",
    )
    assert r_mm3_bad["status"] == "refuted", r_mm3_bad

    r_ad = _prove(
        tmp_path,
        src,
        "kernel abs_diff_ok\ngrid 16\nthreadgroup 16\n"
        "buffer 0 a u32[16]\nbuffer 1 b u32[16]\nbuffer 2 out u32[16]\n"
        "ensure for i in 0..16: out[i] == (a[i] < b[i] ? b[i] - a[i] : a[i] - b[i])\n",
    )
    assert r_ad["status"] == "proved", r_ad

    r_abs = _prove(
        tmp_path,
        src,
        "kernel abs_signed_ok\ngrid 16\nthreadgroup 16\n"
        "buffer 0 a i32[16]\nbuffer 1 out i32[16]\n"
        "ensure for i in 0..16: out[i] == (a[i] < 0 ? 0 - a[i] : a[i])\n",
    )
    assert r_abs["status"] == "proved", r_abs

    r_exp = _prove(
        tmp_path,
        src,
        "kernel expect_ok\ngrid 32\nthreadgroup 32\n"
        "buffer 0 a u32[16]\nbuffer 1 out u32[32]\n"
        "ensure for i in 0..32: out[i] == (i < 16 ? a[i] : 0)\n",
    )
    assert r_exp["status"] == "proved", r_exp
