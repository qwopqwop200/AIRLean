"""Lean stage B finder (`airlean.leanstageb`) on real compiled kernels: buggy / fixed pairs
and clean kernels.

Each *_bug kernel must produce exactly one DEFINITE finding of the expected kind (SUSPECT
findings are allowed, they are not bugs by default), each *_ok twin and every clean kernel
no finding at all.
"""
from __future__ import annotations

from functools import cache
from pathlib import Path

import numpy as np
import pytest

from airlean.air.compile import compile_metal
from airlean.dispatch import DEFINITE, BufferBinding, BytesBinding, Dispatch
from airlean.engine.runopts import SemOptions
from airlean.lean import stageb as leanstageb

KDIR = Path(__file__).parents[1] / "kernels"

pytestmark = pytest.mark.toolchain


@cache
def ll_path(src: str = "sem_cases.metal") -> str:
    return str(compile_metal(KDIR / src))


def buf(index, arr=None, nbytes=None, valid=True, **kw):
    if arr is not None:
        data = np.ascontiguousarray(arr).tobytes()
        return BufferBinding(index=index, length=len(data), data=data, data_valid=valid, **kw)
    return BufferBinding(index=index, length=nbytes, data=None, data_valid=False, **kw)


def u32(index, v):
    return BytesBinding(index=index, data=np.uint32(v).tobytes())


def i32(index, v):
    return BytesBinding(index=index, data=np.int32(v).tobytes())


def dispatch(kernel, grid, tptg, buffers=(), bytes_args=(), kind="threads", tgmem=None):
    return Dispatch(kernel=kernel, dispatch_kind=kind, grid=tuple(grid) + (1,) * (3 - len(grid)),
                    threads_per_threadgroup=tuple(tptg) + (1,) * (3 - len(tptg)),
                    buffers=list(buffers), bytes_args=list(bytes_args),
                    threadgroup_memory=tgmem or {})


def run(kernel, d, src="sem_cases.metal", **kw):
    r = leanstageb.run_dispatch(ll_path(src), d, **kw)
    assert r.unsupported is None, r.unsupported
    return r


def definite(r):
    return sorted({f.kind for f in r.findings if f.tier == DEFINITE})


def assert_only(r, kind):
    kinds = sorted({f.kind for f in r.findings if f.tier == DEFINITE})
    assert kinds == [kind], [(f.kind, f.tier, f.line, f.message) for f in r.findings]


def assert_clean(r):
    assert r.findings == [], [(f.kind, f.tier, f.line, f.message) for f in r.findings]


rng = np.random.default_rng(1)


# --------------------------------------------------------------------------- oob
@pytest.mark.parametrize("k", ["oob_read_bug", "oob_read_ok"])
def test_oob_read(k):
    n = 1000
    a = rng.standard_normal(n).astype(np.float32)
    d = dispatch(k, (4,), (256,), kind="threadgroups",
                 buffers=[buf(0, a), buf(1, np.zeros(1024, np.float32))], bytes_args=[u32(2, n)])
    r = run(k, d)
    if k.endswith("bug"):
        assert_only(r, "oob-read")
        f = r.findings[0]
        assert f.details["offset"] == 4000 and f.details["size"] == 4000
        assert f.thread == ((3, 0, 0), (232, 0, 0))
    else:
        assert_clean(r)
        if r.buffers_out:
            out = np.frombuffer(r.buffers_out[1], np.float32)
            assert np.array_equal(out[:n], a * 2) and not out[n:].any()


@pytest.mark.parametrize("grid,kind", [((0,), "threadgroups"), ((4, 0), "threadgroups"), ((0,), "threads")])
@pytest.mark.parametrize("tg_sample", ["auto", "all"])
def test_empty_grid_runs_no_threadgroup(grid, kind, tg_sample):
    """A launch with no threadgroups along an axis runs nothing on the GPU (ggml dispatches
    SET_ROWS with a grid of 0 x 2 x 3). The corner groups used to include x = X - 1 = -1."""
    a = rng.standard_normal(1000).astype(np.float32)
    d = dispatch("oob_read_bug", grid, (256,), kind=kind,
                 buffers=[buf(0, a), buf(1, np.zeros(1024, np.float32))], bytes_args=[u32(2, 1000)])
    r = run("oob_read_bug", d, tg_sample=tg_sample)
    assert list(r.threadgroups_run) == []
    assert_clean(r)


@pytest.mark.parametrize("k", ["oob_write_bug", "oob_write_ok"])
def test_oob_write(k):
    n = 1000
    a = rng.standard_normal(n).astype(np.float32)
    d = dispatch(k, (1024,), (256,), buffers=[buf(0, a), buf(1, np.zeros(n, np.float32))],
                 bytes_args=[u32(2, n)], kind="threads")
    d.grid = (1024, 1, 1)
    r = run(k, d)
    if k.endswith("bug"):
        assert_only(r, "oob-write")
    else:
        assert_clean(r)
        if r.buffers_out:
            assert np.array_equal(np.frombuffer(r.buffers_out[1], np.float32), a)


# --------------------------------------------------------------------------- races
@pytest.mark.parametrize("k", ["clamp_inplace_ok", "clamp_inplace_store_bug",
                               "clamp_inplace_branch_bug"])
def test_racing_read_counts_where_its_value_is_used(k):
    """Surplus threads of the last threadgroup read row 0 while its owner writes it in place:
    a DEFINITE race only when the value read reaches a store, address or branch."""
    x = np.abs(rng.standard_normal(96)).astype(np.float32) + 1
    d = dispatch(k, (96,), (32,), buffers=[buf(0, x), buf(1, np.zeros(96, np.float32))],
                 bytes_args=[u32(2, 70)])
    r = run(k, d)
    races = [f for f in r.findings if f.kind == "race"]
    if k.endswith("bug"):
        assert_only(r, "race")
        assert "the value read is used as" in races[0].message, races[0].message
    else:
        assert definite(r) == [] and races, [(f.tier, f.message) for f in r.findings]
        assert races[0].details.get("unused_read"), races[0].message


@pytest.mark.parametrize("k", ["tg_race_bug", "tg_race_ok"])
def test_tg_race(k):
    a = rng.standard_normal(128).astype(np.float32)
    d = dispatch(k, (128,), (64,), buffers=[buf(0, a), buf(1, np.zeros(128, np.float32))])
    r = run(k, d)
    if k.endswith("bug"):
        assert_only(r, "race")
    else:
        assert_clean(r)
        if r.buffers_out:
            out = np.frombuffer(r.buffers_out[1], np.float32).reshape(2, 64)
            ar = a.reshape(2, 64)
            assert np.array_equal(out, np.roll(ar, -1, axis=1) + ar)


@pytest.mark.parametrize("k", ["xtg_race_bug", "xtg_race_ok"])
def test_cross_tg_race(k):
    d = dispatch(k, (4,), (32,), kind="threadgroups", buffers=[buf(0, np.zeros(1, np.uint32))])
    r = run(k, d)
    if k.endswith("bug"):
        assert_only(r, "race")
    else:
        assert_clean(r)
        if r.buffers_out:
            assert np.frombuffer(r.buffers_out[0], np.uint32)[0] == 0 + 1 + 2 + 3


# --------------------------------------------------------------------------- barriers
@pytest.mark.parametrize("k", ["barrier_div_bug", "barrier_div_ok"])
def test_barrier_divergence(k):
    d = dispatch(k, (64,), (64,), buffers=[buf(0, np.zeros(64, np.float32))])
    r = run(k, d)
    if k.endswith("bug"):
        assert_only(r, "barrier-divergence")
    else:
        assert_clean(r)
        if r.buffers_out:
            out = np.frombuffer(r.buffers_out[0], np.float32)
            lid = np.arange(64, dtype=np.float32)
            ref = np.where(lid < 16, 63 - lid, 2 * lid + (lid - 16))
            assert np.array_equal(out, ref)


# --------------------------------------------------------------------------- uninit
@pytest.mark.parametrize("k", ["uninit_bug", "uninit_ok"])
def test_uninit(k):
    d = dispatch(k, (64,), (64,), buffers=[buf(0, np.zeros(64, np.float32))])
    r = run(k, d)
    if k.endswith("bug"):
        assert_only(r, "uninit-read")
    else:
        assert_clean(r)


_UNINIT_MEMCPY_SRC = r"""
#include <metal_stdlib>
using namespace metal;

struct Padded {
    uchar tag;
    uint val;
};

// Byte-wise uchar* type-punned memcpy of a padded struct: padding bytes 1..3 are copied,
// but only the initialised fields (tag, val) are read back.
kernel void uninit_memcpy_ok(
    device const uint* inp [[buffer(0)]],
    device uint* out [[buffer(1)]],
    uint gid [[thread_position_in_grid]],
    uint lid [[thread_position_in_threadgroup]]) {
    threadgroup Padded src[32];
    threadgroup Padded dst[32];
    src[lid].tag = uchar(inp[gid] & 0xffu);
    src[lid].val = inp[gid] + 1u;
    threadgroup_barrier(mem_flags::mem_threadgroup);
    threadgroup const uchar* sp = reinterpret_cast<threadgroup const uchar*>(&src[lid]);
    threadgroup uchar* dp = reinterpret_cast<threadgroup uchar*>(&dst[lid]);
    for (uint i = 0; i < sizeof(Padded); ++i) dp[i] = sp[i];
    threadgroup_barrier(mem_flags::mem_threadgroup);
    out[gid] = uint(dst[lid].tag) + dst[lid].val;
}

// Buggy twin: same byte-wise copy, then reads a copied padding byte and uses it.
kernel void uninit_memcpy_bug(
    device const uint* inp [[buffer(0)]],
    device uint* out [[buffer(1)]],
    uint gid [[thread_position_in_grid]],
    uint lid [[thread_position_in_threadgroup]]) {
    threadgroup Padded src[32];
    threadgroup Padded dst[32];
    src[lid].tag = uchar(inp[gid] & 0xffu);
    src[lid].val = inp[gid] + 1u;
    threadgroup_barrier(mem_flags::mem_threadgroup);
    threadgroup const uchar* sp = reinterpret_cast<threadgroup const uchar*>(&src[lid]);
    threadgroup uchar* dp = reinterpret_cast<threadgroup uchar*>(&dst[lid]);
    for (uint i = 0; i < sizeof(Padded); ++i) dp[i] = sp[i];
    threadgroup_barrier(mem_flags::mem_threadgroup);
    out[gid] = (uint(dp[1]) > 0u) ? (dst[lid].val + 7u) : dst[lid].val;
}

// Struct assignment lowered by Clang to a type-punned i64 load/store across padding bytes:
// initialised fields (tag, val) must stay clean.
kernel void uninit_struct_copy_ok(
    device const uint* inp [[buffer(0)]],
    device uint* out [[buffer(1)]],
    uint gid [[thread_position_in_grid]],
    uint lid [[thread_position_in_threadgroup]]) {
    threadgroup Padded src[32];
    threadgroup Padded dst[32];
    src[lid].tag = uchar(inp[gid] & 0xffu);
    src[lid].val = inp[gid] + 1u;
    threadgroup_barrier(mem_flags::mem_threadgroup);
    dst[lid] = src[lid];
    threadgroup_barrier(mem_flags::mem_threadgroup);
    out[gid] = uint(dst[lid].tag) + dst[lid].val;
}

// Buggy twin of struct assignment: reads copied padding byte 1 after the i64 copy.
kernel void uninit_struct_copy_bug(
    device const uint* inp [[buffer(0)]],
    device uint* out [[buffer(1)]],
    uint gid [[thread_position_in_grid]],
    uint lid [[thread_position_in_threadgroup]]) {
    threadgroup Padded src[32];
    threadgroup Padded dst[32];
    src[lid].tag = uchar(inp[gid] & 0xffu);
    src[lid].val = inp[gid] + 1u;
    threadgroup_barrier(mem_flags::mem_threadgroup);
    dst[lid] = src[lid];
    threadgroup_barrier(mem_flags::mem_threadgroup);
    threadgroup const uchar* dp = reinterpret_cast<threadgroup const uchar*>(&dst[lid]);
    out[gid] = (uint(dp[1]) > 0u) ? (dst[lid].val + 7u) : dst[lid].val;
}

// Byte-wise type-punned float -> uint memcpy in thread-private memory.
kernel void uninit_typepun_float_uint_ok(
    device const float* inp [[buffer(0)]],
    device uint* out [[buffer(1)]],
    uint gid [[thread_position_in_grid]]) {
    float f = inp[gid];
    uint u;
    thread const uchar* sp = reinterpret_cast<thread const uchar*>(&f);
    thread uchar* dp = reinterpret_cast<thread uchar*>(&u);
    for (uint i = 0; i < 4; ++i) dp[i] = sp[i];
    out[gid] = u;
}
"""


@pytest.mark.parametrize("k", [
    "uninit_memcpy_ok",
    "uninit_memcpy_bug",
    "uninit_struct_copy_ok",
    "uninit_struct_copy_bug",
    "uninit_typepun_float_uint_ok",
])
def test_uninit_typepun_memcpy(k, tmp_path):
    """L15 audit: byte-wise and Clang i64-lowered type-punned copies of padded structs must not
    report DEFINITE uninit-read when only initialised bytes are used, while using a copied
    uninitialised padding byte must still report DEFINITE uninit-read."""
    src = tmp_path / "uninit_memcpy.metal"
    src.write_text(_UNINIT_MEMCPY_SRC)
    ll = str(compile_metal(src))
    inp = np.arange(32, dtype=np.float32 if "float" in k else np.uint32)
    out = np.zeros(32, dtype=np.uint32)
    d = dispatch(k, (32,), (32,), buffers=[buf(0, inp), buf(1, out)])
    r = leanstageb.run_dispatch(ll, d)
    assert r.unsupported is None, r.unsupported
    if k.endswith("_bug"):
        assert_only(r, "uninit-read")
    else:
        assert_clean(r)


# --------------------------------------------------------------------------- int overflow
@pytest.mark.parametrize("k", ["idx_overflow_bug", "idx_overflow_ok"])
def test_index_overflow(k):
    n = 64
    a = rng.standard_normal(n).astype(np.float32)
    d = dispatch(k, (8,), (8,), buffers=[buf(0, a), buf(1, np.zeros(8, np.float32))],
                 bytes_args=[i32(2, 0x40000000), i32(3, n)])
    r = run(k, d)
    if k.endswith("bug"):
        assert_only(r, "int-overflow")
    else:
        assert_clean(r)


# --------------------------------------------------------------------------- div by zero
@pytest.mark.parametrize("k", ["div_zero_bug", "div_zero_ok"])
def test_div_zero(k):
    a = np.arange(32, dtype=np.int32)
    d = dispatch(k, (32,), (32,), buffers=[buf(0, a), buf(1, np.zeros(32, np.int32))],
                 bytes_args=[i32(2, 0)])
    r = run(k, d)
    if k.endswith("bug"):
        assert_only(r, "div-by-zero")
    else:
        assert_clean(r)


def test_div_ok_values():
    a = np.arange(-16, 16, dtype=np.int32)
    k = "div_zero_bug"
    d = dispatch(k, (32,), (32,), buffers=[buf(0, a), buf(1, np.zeros(32, np.int32))],
                 bytes_args=[i32(2, -3)])
    r = run(k, d)
    assert_clean(r)
    if r.buffers_out:
        assert np.array_equal(np.frombuffer(r.buffers_out[1], np.int32), np.trunc(a / -3).astype(np.int32))


# --------------------------------------------------------------------------- inactive lane
@pytest.mark.parametrize("k", ["shuffle_inactive_bug", "shuffle_inactive_ok"])
def test_inactive_lane(k):
    a = rng.standard_normal(24).astype(np.float32)
    d = dispatch(k, (24,), (24,), buffers=[buf(0, a), buf(1, np.zeros(24, np.float32))])
    r = run(k, d)
    if k.endswith("bug"):
        assert_only(r, "inactive-lane-read")
    else:
        assert_clean(r)
        if r.buffers_out:
            out = np.frombuffer(r.buffers_out[1], np.float32)
            ref = a.copy()
            ref[:8] = a[:8] + a[16:24]
            assert np.array_equal(out, ref)


# --------------------------------------------------------------------------- misaligned
@pytest.mark.parametrize("off,bug", [(1, "suspect"), (4, False)])
def test_misaligned(off, bug):
    # float4 at a float (4-byte) offset: only the 16-byte vector alignment the IR claims is
    # violated; Apple GPUs align vector accesses per element (docs/apple-gpu.md 3.4), so it is
    # SUSPECT (Apple MPS convolution gradients load float2 pairs of 65-float tile rows)
    k = "misaligned_bug"
    a = rng.standard_normal(64).astype(np.float32)
    d = dispatch(k, (8,), (8,), buffers=[buf(0, a), buf(1, np.zeros(32, np.float32))],
                 bytes_args=[u32(2, off)])
    r = run(k, d)
    if bug:
        assert definite(r) == []
        assert {(f.kind, f.tier) for f in r.findings} == {("misaligned", "suspect")}
        assert all(f.details.get("element_aligned") == 4 for f in r.findings)
    else:
        assert_clean(r)
        if r.buffers_out:
            assert np.array_equal(np.frombuffer(r.buffers_out[1], np.float32), a[4:36])


@pytest.mark.parametrize("off,tier", [(2, "definite"), (6, "definite"), (4, "suspect"),
                                      (16, None)])
def test_misaligned_below_element_alignment(off, tier):
    # a float4 at a byte offset that is not a multiple of 4: the hardware rounds each element
    # down and reads other bytes -> DEFINITE
    k = "misaligned_elem_bug"
    a = rng.standard_normal(64).astype(np.float32)
    d = dispatch(k, (8,), (8,), buffers=[buf(0, a), buf(1, np.zeros(32, np.float32))],
                 bytes_args=[u32(2, off)])
    r = run(k, d)
    if tier is None:
        assert_clean(r)
    else:
        assert {(f.kind, f.tier) for f in r.findings} == {("misaligned", tier)}


# --------------------------------------------------------------------------- clean kernels
@pytest.mark.parametrize("n,tg", [(1000, 256), (100, 64), (4096, 1024), (37, 96)])
def test_reduce_sum_clean(n, tg):
    a = rng.standard_normal(n).astype(np.float32)
    ntg = (n + tg - 1) // tg
    d = dispatch("reduce_sum", (ntg,), (tg,), kind="threadgroups",
                 buffers=[buf(0, a), buf(1, np.zeros(ntg, np.float32))], bytes_args=[u32(2, n)])
    r = run("reduce_sum", d)
    assert_clean(r)
    if r.buffers_out:
        out = np.frombuffer(r.buffers_out[1], np.float32)
        ref = np.pad(a, (0, ntg * tg - n)).reshape(ntg, tg).astype(np.float64).sum(1)
        assert np.allclose(out, ref, rtol=1e-5, atol=1e-5)


@pytest.mark.parametrize("rows,n,tg", [(3, 100, 64), (2, 1000, 256), (1, 33, 32)])
def test_softmax_clean(rows, n, tg):
    x = (rng.standard_normal((rows, n)) * 3).astype(np.float32)
    d = dispatch("softmax_row", (rows,), (tg,), kind="threadgroups",
                 buffers=[buf(0, x), buf(1, np.zeros_like(x))], bytes_args=[u32(2, n)])
    r = run("softmax_row", d)
    assert_clean(r)
    if r.buffers_out:
        out = np.frombuffer(r.buffers_out[1], np.float32).reshape(rows, n)
        e = np.exp(x.astype(np.float64) - x.max(1, keepdims=True))
        assert np.allclose(out, e / e.sum(1, keepdims=True), rtol=1e-5, atol=1e-7)


def test_histogram_clean():
    n = 300
    a = rng.integers(0, 1000, n).astype(np.uint32)
    d = dispatch("histogram", (n,), (64,), buffers=[buf(0, a), buf(1, np.zeros(16, np.uint32))],
                 bytes_args=[u32(2, n)])
    r = run("histogram", d)
    assert_clean(r)
    if r.buffers_out:
        assert np.array_equal(np.frombuffer(r.buffers_out[1], np.uint32),
                              np.bincount(a % 16, minlength=16))


def test_generated_inputs_are_suspect_only():
    # no data for the input -> generated & tainted; the OOB read is still DEFINITE because
    # its address does not depend on generated data, but nothing data-dependent is.
    n = 1000
    d = dispatch("oob_read_bug", (4,), (256,), kind="threadgroups",
                 buffers=[buf(0, nbytes=4 * n), buf(1, nbytes=4096)], bytes_args=[u32(2, n)])
    r = run("oob_read_bug", d)
    assert definite(r) == ["oob-read"]


def test_tg_sampling():
    n = 1 << 16
    d = dispatch("oob_read_ok", (n // 32,), (32,), kind="threadgroups",
                 buffers=[buf(0, nbytes=4 * n), buf(1, nbytes=4 * n)], bytes_args=[u32(2, n)])
    r = run("oob_read_ok", d, options=SemOptions(shape_threadgroups=False, tg_extra_time=0))
    assert_clean(r)
    tgs = r.threadgroups_run
    assert (0, 0, 0) in tgs and (n // 32 - 1, 0, 0) in tgs and len(tgs) <= 16
    # default: also the power-of-two boundary groups and the groups crossing 2^15 threads,
    # plus adaptive random groups (bounded)
    r = run("oob_read_ok", d)
    assert_clean(r)
    tgs = r.threadgroups_run
    assert {(1023, 0, 0), (1024, 0, 0), ((1 << 15) // 32, 0, 0)} <= set(tgs)
    assert len(tgs) <= 8 + 24 + 4 + 64
    r2 = run("oob_read_ok", d, tg_sample=[(5, 0, 0), (7, 0, 0)])
    assert r2.threadgroups_run == [(5, 0, 0), (7, 0, 0)]


def test_memflags_strict():
    a = rng.standard_normal(128).astype(np.float32)
    d = dispatch("tg_race_memnone", (128,), (64,),
                 buffers=[buf(0, a), buf(1, np.zeros(128, np.float32))])
    assert_clean(run("tg_race_memnone", d))
    r = run("tg_race_memnone", d, options=SemOptions(strict_memflags=True))
    assert definite(r) == [] and {f.kind for f in r.findings} == {"race"}


def test_function_constants():
    d = dispatch("fconst", (8,), (8,), buffers=[buf(0, np.zeros(8, np.int32))])
    d.function_constants = {"3": {"type": "int", "value": 5}, "4": {"type": "bool", "value": True}}
    r = run("fconst", d)
    assert_clean(r)
    if r.buffers_out:
        assert list(np.frombuffer(r.buffers_out[0], np.int32)) == [1000 + 5 * i for i in range(8)]


def sgmm_neg_origin(ox, oy, epr):
    a = np.arange(1, 161, dtype=np.float32)
    o = BytesBinding(index=2, data=np.array([ox, oy, epr, 0], np.int64).tobytes())
    return dispatch("sgmm_neg_origin", (32,), (32,),
                    buffers=[buf(0, a), buf(1, np.zeros(160, np.float32))], bytes_args=[o])


@pytest.mark.parametrize("ox,oy,epr", [(-2, -1, 8), (-2, -1, -8), (3, -2, -16)])
def test_simdgroup_matrix_negative_origin_and_stride(ox, oy, epr):
    """simdgroup_matrix load / store take origin and stride as signed 64-bit values (MEASURED:
    origin -2 reads 2 elements before the pointer, docs/apple-gpu.md 4.17): no finding, and the
    copy covers exactly the 64 addresses of the 8x8 block."""
    r = run("sgmm_neg_origin", sgmm_neg_origin(ox, oy, epr))
    assert r.findings == []
    want = np.zeros(160, np.float32)
    for row in range(8):
        for col in range(8):
            k = 80 + (col + ox) + (row + oy) * epr
            want[k] = k + 1
    if r.buffers_out:
        assert (np.frombuffer(r.buffers_out[1], np.float32) == want).all()


def test_simdgroup_matrix_origin_before_the_buffer():
    """An origin that reaches before the buffer is an out-of-bounds read, not a null access."""
    r = run("sgmm_neg_origin", sgmm_neg_origin(0, -11, 8))
    assert {(f.kind, f.tier) for f in r.findings} >= {("oob-read", DEFINITE)}
    assert all("null" not in f.message for f in r.findings)


_GEOM_PACK_SRC = """#include <metal_stdlib>
using namespace metal;
kernel void geom_pack_bug(
    device const float4* a [[buffer(0)]],
    device const float4* b [[buffer(1)]],
    device float4* out [[buffer(2)]],
    device uint* pout [[buffer(3)]],
    uint i [[thread_position_in_grid]]
) {
    float3 x = a[i].xyz;
    float3 y = b[i].xyz;
    float l = length(x) + distance(x, y) + dot(x, y);
    float3 n = normalize(x) + cross(x, y) + reflect(x, y) + refract(x, y, 0.5f) + faceforward(x, y, x);
    uint p1 = pack_float_to_unorm4x8(a[i]);
    uint p2 = pack_float_to_snorm4x8(a[i]);
    uint p3 = pack_float_to_unorm2x16(a[i].xy);
    uint p4 = pack_float_to_snorm2x16(a[i].xy);
    uint p5 = pack_float_to_srgb_unorm4x8(a[i]);
    float4 u = unpack_unorm4x8_to_float(p1) + unpack_snorm4x8_to_float(p2) + unpack_unorm4x8_srgb_to_float(p5);
    float2 u2 = unpack_unorm2x16_to_float(p3) + unpack_snorm2x16_to_float(p4);
    out[i + 1] = float4(n + l, u.x + u2.x);
    pout[i] = p1 ^ p2 ^ p3 ^ p4 ^ p5;
}
kernel void geom_pack_ok(
    device const float4* a [[buffer(0)]],
    device const float4* b [[buffer(1)]],
    device float4* out [[buffer(2)]],
    device uint* pout [[buffer(3)]],
    uint i [[thread_position_in_grid]]
) {
    float3 x = a[i].xyz;
    float3 y = b[i].xyz;
    float l = length(x) + distance(x, y) + dot(x, y);
    float3 n = normalize(x) + cross(x, y) + reflect(x, y) + refract(x, y, 0.5f) + faceforward(x, y, x);
    uint p1 = pack_float_to_unorm4x8(a[i]);
    uint p2 = pack_float_to_snorm4x8(a[i]);
    uint p3 = pack_float_to_unorm2x16(a[i].xy);
    uint p4 = pack_float_to_snorm2x16(a[i].xy);
    uint p5 = pack_float_to_srgb_unorm4x8(a[i]);
    float4 u = unpack_unorm4x8_to_float(p1) + unpack_snorm4x8_to_float(p2) + unpack_unorm4x8_srgb_to_float(p5);
    float2 u2 = unpack_unorm2x16_to_float(p3) + unpack_snorm2x16_to_float(p4);
    out[i] = float4(n + l, u.x + u2.x);
    pout[i] = p1 ^ p2 ^ p3 ^ p4 ^ p5;
}
"""


@pytest.mark.parametrize("k", ["geom_pack_bug", "geom_pack_ok"])
def test_compiled_geom_and_packing_kernel_not_unsupported(k, tmp_path):
    """F7: custom MSL kernels using length/distance/normalize/cross/reflect/refract/faceforward
    and pack/unpack builtins do not stop with unsupported."""
    src = tmp_path / "geom_pack.metal"
    src.write_text(_GEOM_PACK_SRC)
    ll = str(compile_metal(src))
    a = np.ones((8, 4), dtype=np.float32) * 0.5
    b = np.ones((8, 4), dtype=np.float32) * 0.25
    d = dispatch(k, (8,), (8,), buffers=[
        buf(0, a), buf(1, b), buf(2, np.zeros((8, 4), np.float32)), buf(3, np.zeros(8, np.uint32)),
    ])
    r = leanstageb.run_dispatch(ll, d)
    assert r.unsupported is None, r.unsupported
    if k.endswith("_bug"):
        assert_only(r, "oob-write")
    else:
        assert_clean(r)


_COHERENT_SRC = """
#include <metal_stdlib>
using namespace metal;

kernel void coh_bug(
    coherent(device) volatile device int* src [[buffer(0)]],
    coherent(device) volatile device int* dst [[buffer(1)]],
    uint tid [[thread_position_in_grid]])
{
    int v = src[tid];
    dst[tid + 4] = v + 1;
}

kernel void coh_ok(
    coherent(device) volatile device int* src [[buffer(0)]],
    coherent(device) volatile device int* dst [[buffer(1)]],
    uint tid [[thread_position_in_grid]])
{
    int v = src[tid];
    dst[tid] = v + 1;
}
"""


@pytest.mark.toolchain
@pytest.mark.parametrize("k", ["coh_bug", "coh_ok"])
def test_coherent_device_msl32_buggy_and_fixed(tmp_path, k):
    """F1: MSL 3.2 coherent(device) kernels execute without unsupported stops, catch OOB writes,
    and verify through `airlean-check` witness replay."""
    import json

    from airlean.engine import verify

    src = tmp_path / "coh.metal"
    src.write_text(_COHERENT_SRC)
    ll = str(compile_metal(src, std="metal3.2"))
    d = dispatch(k, (4,), (4,), buffers=[
        buf(0, np.arange(4, dtype=np.int32)),
        buf(1, np.zeros(4, dtype=np.int32)),
    ])
    r = leanstageb.run_dispatch(ll, d)
    assert r.unsupported is None, r.unsupported
    if k == "coh_bug":
        assert_only(r, "oob-write")
        rec = tmp_path / "coh.jsonl"
        rec.write_text(d.to_json() + "\n")
        lines = verify.dispatch_lines(rec, {d.key()})
        cert = verify.certificate(r.findings[0], d, d, ll, rec, lines[d.key()])
        cp = tmp_path / "coh.cert.json"
        cp.write_text(json.dumps(cert))
        verdict, why = verify.lean_check(cp)
        assert verdict == verify.VERIFIED, why
    else:
        assert_clean(r)


_GLOBAL_BUILTINS_SRC = """
#include <metal_stdlib>
using namespace metal;

const uint g_gid [[thread_position_in_grid]];
const ushort g_lid [[thread_position_in_threadgroup]];
const uint g_tgid [[threadgroup_position_in_grid]];
const ushort g_tpg [[threads_per_threadgroup]];
const uint g_gsize [[threads_per_grid]];
const uint g_ngrp [[threadgroups_per_grid]];
const uint g_lidx [[thread_index_in_threadgroup]];
const uint g_sgidx [[simdgroup_index_in_threadgroup]];
const uint g_lane [[thread_index_in_simdgroup]];
const uint g_nsg [[simdgroups_per_threadgroup]];

kernel void gb_bug(device uint* dst [[buffer(0)]]) {
    uint sum = uint(g_lid) + g_tgid + uint(g_tpg) + g_gsize + g_ngrp + g_lidx + g_sgidx + g_lane + g_nsg;
    dst[g_gid + 4] = sum;
}

kernel void gb_ok(device uint* dst [[buffer(0)]]) {
    uint sum = uint(g_lid) + g_tgid + uint(g_tpg) + g_gsize + g_ngrp + g_lidx + g_sgidx + g_lane + g_nsg;
    dst[g_gid] = sum;
}
"""


@pytest.mark.toolchain
@pytest.mark.parametrize("k", ["gb_bug", "gb_ok"])
def test_global_builtins_buggy_and_fixed(tmp_path, k):
    """Program-scope global built-ins (`air.get_global_id` etc.) execute cleanly in Stage B
    and witness replay without unsupported stops."""
    import json

    from airlean.engine import verify

    src = tmp_path / "gb.metal"
    src.write_text(_GLOBAL_BUILTINS_SRC)
    ll = str(compile_metal(src, std="metal3.2"))
    d = dispatch(k, (4,), (4,), buffers=[buf(0, np.zeros(4, dtype=np.uint32))])
    r = leanstageb.run_dispatch(ll, d)
    assert r.unsupported is None, r.unsupported
    if k == "gb_bug":
        assert_only(r, "oob-write")
        rec = tmp_path / "gb.jsonl"
        rec.write_text(d.to_json() + "\n")
        lines = verify.dispatch_lines(rec, {d.key()})
        cert = verify.certificate(r.findings[0], d, d, ll, rec, lines[d.key()])
        cp = tmp_path / "gb.cert.json"
        cp.write_text(json.dumps(cert))
        verdict, why = verify.lean_check(cp)
        assert verdict == verify.VERIFIED, why
    else:
        assert_clean(r)


_FC_DEFINED_SRC = """
#include <metal_stdlib>
using namespace metal;

constant int k_off [[function_constant(0)]];

kernel void fc_def_test(device int* dst [[buffer(0)]], uint gid [[thread_position_in_grid]]) {
    int off = is_function_constant_defined(k_off) ? k_off : 0;
    dst[gid + uint(off)] = int(gid);
}
"""


@pytest.mark.toolchain
@pytest.mark.parametrize("defined", [True, False])
def test_is_function_constant_defined_buggy_and_fixed(tmp_path, defined):
    """`air.is_function_constant_defined` resolves defined vs undefined function constants
    accurately in both Stage B and Lean witness replay."""
    import json

    from airlean.engine import verify

    src = tmp_path / "fcdef.metal"
    src.write_text(_FC_DEFINED_SRC)
    ll = str(compile_metal(src, std="metal3.2"))
    fcs = {"0": {"value": 4}} if defined else {}
    d = dispatch("fc_def_test", (4,), (4,), buffers=[buf(0, np.zeros(4, dtype=np.int32))])
    d.function_constants = fcs
    r = leanstageb.run_dispatch(ll, d)
    assert r.unsupported is None, r.unsupported
    if defined:
        assert_only(r, "oob-write")
        rec = tmp_path / "fcdef.jsonl"
        rec.write_text(d.to_json() + "\n")
        lines = verify.dispatch_lines(rec, {d.key()})
        cert = verify.certificate(r.findings[0], d, d, ll, rec, lines[d.key()])
        cp = tmp_path / "fcdef.cert.json"
        cp.write_text(json.dumps(cert))
        verdict, why = verify.lean_check(cp)
        assert verdict == verify.VERIFIED, why
    else:
        assert_clean(r)


_TAINTED_MEMSET_SRC = """
#include <metal_stdlib>
using namespace metal;

kernel void tm_bug(
    device const float* inp [[buffer(0)]],
    device int* out [[buffer(1)]],
    uint gid [[thread_position_in_grid]])
{
    uchar scratch[64];
    for (int i = 0; i < 64; i++) scratch[i] = 1;
    // Approximate branch condition -> tainted path
    if (metal::sin(inp[gid]) > 0.0f) {
        for (int i = 0; i < 64; i++) scratch[i] = 0;
    }
    int v = int(scratch[gid & 63]);
    // Exact OOB write after the tainted memset must still be caught as DEFINITE
    out[gid + 4] = v;
}

kernel void tm_ok(
    device const float* inp [[buffer(0)]],
    device int* out [[buffer(1)]],
    uint gid [[thread_position_in_grid]])
{
    uchar scratch[64];
    for (int i = 0; i < 64; i++) scratch[i] = 1;
    if (metal::sin(inp[gid]) > 0.0f) {
        for (int i = 0; i < 64; i++) scratch[i] = 0;
    }
    out[gid] = int(scratch[gid & 63]);
}
"""


@pytest.mark.toolchain
@pytest.mark.parametrize("k", ["tm_bug", "tm_ok"])
def test_tainted_memset_buggy_and_fixed(tmp_path, k):
    """`llvm.memset` on a tainted path does not fail with unsupported, still catches exact
    subsequent OOB writes, and produces zero false positives on clean kernels."""
    src = tmp_path / "tmemset.metal"
    src.write_text(_TAINTED_MEMSET_SRC)
    ll = str(compile_metal(src, std="metal3.2"))
    d = dispatch(k, (4,), (4,), buffers=[
        buf(0, np.array([1.0, 2.0, 3.0, 4.0], dtype=np.float32)),
        buf(1, np.zeros(4, dtype=np.int32)),
    ])
    r = leanstageb.run_dispatch(ll, d)
    assert r.unsupported is None, r.unsupported
    if k == "tm_bug":
        assert_only(r, "oob-write")
    else:
        assert_clean(r)
