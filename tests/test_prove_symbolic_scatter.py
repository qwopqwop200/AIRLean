"""J6: symbolic scatter stores and linear-size symbolic race checking in `airlean prove`.

Covers:
1. Multi-thread permutation scatter (`examples/prove/scatter.metal`): proved when indices are in
   bounds and pairwise distinct; refuted/unknown without distinctness, without bounds, or with a
   wrong postcondition.
2. Single-thread dynamic-index scatter loop (`for k in 0..4: out[idx[k]] = src[k]`): proved and
   buggy twin refuted.
3. Multi-thread scatter in threadgroup memory with barriers + gather readback: proved and buggy
   (missing distinctness) twin not proved.
4. Write-read race between symbolic scatter and a constant read: proved when indices avoid the
   read slot, not proved when they can overlap.
5. Narrow-index (`u8`) scatter into a buffer larger than 2^8 bytes (regression guard for the
   `j - k < 2 ^ aw` uniqueness condition in `selOf`).
6. Float (`f32`) symbolic scatter: proved and buggy twin refuted.
"""
from __future__ import annotations

from pathlib import Path

import pytest

from airlean import prove

EX = Path(__file__).resolve().parents[1] / "examples" / "prove"
pytestmark = [pytest.mark.lean, pytest.mark.toolchain]


@pytest.fixture(scope="module", autouse=True)
def built():
    prove.require()


def _spec(tmp_path: Path, name: str, text: str) -> Path:
    p = tmp_path / f"{name}.spec"
    p.write_text(text)
    return p


def _metal(tmp_path: Path, name: str, text: str) -> Path:
    p = tmp_path / f"{name}.metal"
    p.write_text(text)
    return p


def test_multithread_permutation_scatter_proved(tmp_path):
    spec = _spec(
        tmp_path,
        "perm_scatter",
        "\n".join([
            "kernel scatter",
            "grid 4",
            "threadgroup 4",
            "buffer 0 src u32[4]",
            "buffer 1 idx u32[4]",
            "buffer 2 out u32[4]",
            "require for i in 0..4: idx[i] < 4",
            "require idx[0] != idx[1]",
            "require idx[0] != idx[2]",
            "require idx[0] != idx[3]",
            "require idx[1] != idx[2]",
            "require idx[1] != idx[3]",
            "require idx[2] != idx[3]",
            "ensure for i in 0..4: out[idx[i]] == src[i]",
        ]) + "\n",
    )
    r = prove.prove(EX / "scatter.metal", spec)
    assert r["status"] == "proved", r


def test_multithread_scatter_missing_distinctness_not_proved(tmp_path):
    # Buggy twin: indices are in bounds, but threads 0 and 1 can collide (write-write race).
    spec = _spec(
        tmp_path,
        "race_scatter",
        "\n".join([
            "kernel scatter",
            "grid 4",
            "threadgroup 4",
            "buffer 0 src u32[4]",
            "buffer 1 idx u32[4]",
            "buffer 2 out u32[4]",
            "require for i in 0..4: idx[i] < 4",
            "ensure for i in 0..4: out[idx[i]] == src[i]",
        ]) + "\n",
    )
    r = prove.prove(EX / "scatter.metal", spec)
    assert r["status"] != "proved", r


def test_multithread_scatter_missing_bounds_refuted(tmp_path):
    # Buggy twin: no bounds check -> write out of bounds.
    spec = _spec(
        tmp_path,
        "oob_scatter",
        "\n".join([
            "kernel scatter",
            "grid 4",
            "threadgroup 4",
            "buffer 0 src u32[4]",
            "buffer 1 idx u32[4]",
            "buffer 2 out u32[4]",
            "require idx[0] != idx[1]",
            "require idx[0] != idx[2]",
            "require idx[0] != idx[3]",
            "require idx[1] != idx[2]",
            "require idx[1] != idx[3]",
            "require idx[2] != idx[3]",
            "ensure for i in 0..4: out[i] == out[i]",
        ]) + "\n",
    )
    r = prove.prove(EX / "scatter.metal", spec)
    assert r["status"] == "refuted", r
    assert r["counterexample"]["kind"] == "fault"


def test_multithread_scatter_wrong_ensure_refuted(tmp_path):
    spec = _spec(
        tmp_path,
        "wrong_scatter",
        "\n".join([
            "kernel scatter",
            "grid 4",
            "threadgroup 4",
            "buffer 0 src u32[4]",
            "buffer 1 idx u32[4]",
            "buffer 2 out u32[4]",
            "require for i in 0..4: idx[i] < 4",
            "require idx[0] != idx[1]",
            "require idx[0] != idx[2]",
            "require idx[0] != idx[3]",
            "require idx[1] != idx[2]",
            "require idx[1] != idx[3]",
            "require idx[2] != idx[3]",
            "ensure for i in 0..4: out[idx[i]] == src[i] + 1",
        ]) + "\n",
    )
    r = prove.prove(EX / "scatter.metal", spec)
    assert r["status"] == "refuted", r
    assert r["counterexample"]["kind"] == "wrong result"


def test_single_thread_scatter_loop_and_buggy_twin(tmp_path):
    src = _metal(
        tmp_path,
        "loop_scatter",
        """
#include <metal_stdlib>
using namespace metal;
kernel void scatter_loop(device const uint* src [[buffer(0)]],
                         device const uint* idx [[buffer(1)]],
                         device uint* out [[buffer(2)]]) {
  for (uint k = 0; k < 4; ++k) {
    out[idx[k]] = src[k];
  }
}
""",
    )
    good = _spec(
        tmp_path,
        "loop_good",
        "\n".join([
            "kernel scatter_loop",
            "grid 1",
            "threadgroup 1",
            "buffer 0 src u32[4]",
            "buffer 1 idx u32[4]",
            "buffer 2 out u32[4]",
            "require for k in 0..4: idx[k] < 4",
            "require idx[0] != idx[1]",
            "require idx[0] != idx[2]",
            "require idx[0] != idx[3]",
            "require idx[1] != idx[2]",
            "require idx[1] != idx[3]",
            "require idx[2] != idx[3]",
            "ensure for k in 0..4: out[idx[k]] == src[k]",
        ]) + "\n",
    )
    r_good = prove.prove(src, good)
    assert r_good["status"] == "proved", r_good

    # Buggy twin: duplicate indices overwrite earlier element, so out[idx[0]] != src[0] when src differs.
    bad = _spec(
        tmp_path,
        "loop_bad",
        "\n".join([
            "kernel scatter_loop",
            "grid 1",
            "threadgroup 1",
            "buffer 0 src u32[4]",
            "buffer 1 idx u32[4]",
            "buffer 2 out u32[4]",
            "require for k in 0..4: idx[k] < 4",
            "ensure for k in 0..4: out[idx[k]] == src[k]",
        ]) + "\n",
    )
    r_bad = prove.prove(src, bad)
    assert r_bad["status"] == "refuted", r_bad
    assert r_bad["counterexample"]["kind"] == "wrong result"


def test_threadgroup_scatter_barrier_gather(tmp_path):
    src = _metal(
        tmp_path,
        "tg_scatter",
        """
#include <metal_stdlib>
using namespace metal;
kernel void tg_perm(device const uint* a [[buffer(0)]],
                    device const uint* idx [[buffer(1)]],
                    device uint* out [[buffer(2)]],
                    threadgroup uint* s [[threadgroup(0)]],
                    uint lid [[thread_position_in_threadgroup]]) {
  s[lid] = 0;
  threadgroup_barrier(mem_flags::mem_threadgroup);
  s[idx[lid]] = a[lid];
  threadgroup_barrier(mem_flags::mem_threadgroup);
  out[lid] = s[idx[lid]];
}
""",
    )
    good = _spec(
        tmp_path,
        "tg_good",
        "\n".join([
            "kernel tg_perm",
            "grid 4",
            "threadgroup 4",
            "buffer 0 a u32[4]",
            "buffer 1 idx u32[4]",
            "buffer 2 out u32[4]",
            "threadgroup_memory 0 16",
            "require for i in 0..4: idx[i] < 4",
            "require idx[0] != idx[1]",
            "require idx[0] != idx[2]",
            "require idx[0] != idx[3]",
            "require idx[1] != idx[2]",
            "require idx[1] != idx[3]",
            "require idx[2] != idx[3]",
            "ensure for i in 0..4: out[i] == a[i]",
        ]) + "\n",
    )
    r_good = prove.prove(src, good)
    assert r_good["status"] == "proved", r_good

    # Without distinctness, threadgroup scatter has a write-write race -> never proved.
    bad = _spec(
        tmp_path,
        "tg_bad",
        "\n".join([
            "kernel tg_perm",
            "grid 4",
            "threadgroup 4",
            "buffer 0 a u32[4]",
            "buffer 1 idx u32[4]",
            "buffer 2 out u32[4]",
            "threadgroup_memory 0 16",
            "require for i in 0..4: idx[i] < 4",
            "ensure for i in 0..4: out[i] == a[i]",
        ]) + "\n",
    )
    r_bad = prove.prove(src, bad)
    assert r_bad["status"] != "proved", r_bad


def test_scatter_write_read_race_obligation(tmp_path):
    src = _metal(
        tmp_path,
        "wr_scatter",
        """
#include <metal_stdlib>
using namespace metal;
kernel void wr_race(device const uint* idx [[buffer(0)]],
                    device uint* buf [[buffer(1)]],
                    device uint* out [[buffer(2)]],
                    uint i [[thread_position_in_grid]]) {
  if (i == 0) {
    buf[idx[0]] = 42u;
  } else {
    out[0] = buf[0];
  }
}
""",
    )
    # Safe when thread 0 avoids index 0 (no write-read race with thread 1).
    safe = _spec(
        tmp_path,
        "wr_safe",
        "\n".join([
            "kernel wr_race",
            "grid 2",
            "threadgroup 2",
            "buffer 0 idx u32[1]",
            "buffer 1 buf u32[4]",
            "buffer 2 out u32[1]",
            "require idx[0] >= 1",
            "require idx[0] < 4",
            "ensure out[0] == old(buf[0])",
            "ensure buf[idx[0]] == 42",
        ]) + "\n",
    )
    r_safe = prove.prove(src, safe)
    assert r_safe["status"] == "proved", r_safe

    # Unsafe when idx[0] may be 0 -> write-read race with thread 1, must NOT be proved.
    racy = _spec(
        tmp_path,
        "wr_racy",
        "\n".join([
            "kernel wr_race",
            "grid 2",
            "threadgroup 2",
            "buffer 0 idx u32[1]",
            "buffer 1 buf u32[4]",
            "buffer 2 out u32[1]",
            "require idx[0] < 4",
            "ensure buf[idx[0]] == 42",
        ]) + "\n",
    )
    r_racy = prove.prove(src, racy)
    assert r_racy["status"] != "proved", r_racy


def test_narrow_u8_index_scatter_no_wrap_overwrite(tmp_path):
    # Regression guard for selOf's `j - k < 2 ^ aw` check:
    # `out` has 300 elements (> 256 = 2^8). A `uchar` index `0` must only touch `out[0]` and NEVER
    # wrap modulo 256 to touch `out[256]`.
    src = _metal(
        tmp_path,
        "u8_scatter",
        """
#include <metal_stdlib>
using namespace metal;
kernel void u8_write(device const uchar* idx [[buffer(0)]],
                     device uchar* out [[buffer(1)]]) {
  out[idx[0]] = 99;
}
""",
    )
    spec = _spec(
        tmp_path,
        "u8_spec",
        "\n".join([
            "kernel u8_write",
            "grid 1",
            "threadgroup 1",
            "buffer 0 idx u8[1]",
            "buffer 1 out u8[300]",
            "require idx[0] == 0",
            "ensure out[0] == 99",
            "ensure out[256] == old(out[256])",
        ]) + "\n",
    )
    r = prove.prove(src, spec)
    assert r["status"] == "proved", r


def test_float_symbolic_scatter(tmp_path):
    src = _metal(
        tmp_path,
        "flt_scatter",
        """
#include <metal_stdlib>
using namespace metal;
kernel void fscatter(device const float* src [[buffer(0)]],
                     device const uint* idx [[buffer(1)]],
                     device float* out [[buffer(2)]],
                     uint i [[thread_position_in_grid]]) {
  out[idx[i]] = src[i];
}
""",
    )
    good = _spec(
        tmp_path,
        "flt_good",
        "\n".join([
            "kernel fscatter",
            "grid 4",
            "threadgroup 4",
            "buffer 0 src f32[4]",
            "buffer 1 idx u32[4]",
            "buffer 2 out f32[4]",
            "require for i in 0..4: idx[i] < 4",
            "require idx[0] != idx[1]",
            "require idx[0] != idx[2]",
            "require idx[0] != idx[3]",
            "require idx[1] != idx[2]",
            "require idx[1] != idx[3]",
            "require idx[2] != idx[3]",
            "ensure for i in 0..4: out[idx[i]] == src[i]",
        ]) + "\n",
    )
    r_good = prove.prove(src, good)
    assert r_good["status"] == "proved", r_good

    bad = _spec(
        tmp_path,
        "flt_bad",
        "\n".join([
            "kernel fscatter",
            "grid 4",
            "threadgroup 4",
            "buffer 0 src f32[4]",
            "buffer 1 idx u32[4]",
            "buffer 2 out f32[4]",
            "require for i in 0..4: idx[i] < 4",
            "ensure for i in 0..4: out[idx[i]] == src[i]",
        ]) + "\n",
    )
    r_bad = prove.prove(src, bad)
    assert r_bad["status"] != "proved", r_bad
