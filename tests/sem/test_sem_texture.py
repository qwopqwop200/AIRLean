"""Textures in the interpreter (tests/sem_ref/texture.py).

The conversions are pinned on edge values here and checked bit-exactly against the GPU for
every format in tests/sem/test_sem_texture_hw.py. The kernels below pin the tiers: an out-of-range
texture access is defined by MSL 2.2 (SUSPECT), a texel of a buffer-backed texture is exact (an
index read from it can give DEFINITE), a texel of any other texture and a sampled value are not.
"""
from __future__ import annotations

import struct

import pytest
from sem_ref.layout import f32_from_bits
from sem_ref.texture import FORMATS, decode, encode

from airlean.dispatch import DEFINITE, SUSPECT, BufferBinding, Dispatch, not_interpreted

R8U, R8S, R16U, R16F, R32F, RG8UI, RGBA8U, RGBA16SI, RGBA32F = 10, 12, 20, 25, 55, 33, 70, 114, 125


def _f32(bits):
    return f32_from_bits(bits)


def test_formats_are_the_common_ones():
    assert len(FORMATS) == 43
    assert FORMATS[RGBA8U] == (4, "unorm", 8) and FORMATS[R16F] == (1, "float", 16)
    assert FORMATS[RGBA32F] == (4, "float", 32) and FORMATS[80] == (4, "unorm", 8)  # BGRA8Unorm
    assert 999 not in FORMATS


@pytest.mark.parametrize("fmt,raw,kind,want", [
    (R8U, b"\x01", "float", [_f32(0x3B808081), 0.0, 0.0, 1.0]),      # 1/255 rounded to float
    (R8S, b"\x80", "float", [-1.0, 0.0, 0.0, 1.0]),                   # -128 -> -1, not -128/127
    (R8S, b"\x81", "half", [-1.0, 0.0, 0.0, 1.0]),
    (RG8UI, b"\xff\x07", "uint", [255, 7, 0, 1]),
    (RGBA16SI, struct.pack("<4h", -1, 2, -32768, 0), "int", [0xFFFFFFFF, 2, 0xFFFF8000, 0]),
    (RGBA8U, b"\0\0\0\0", "float", [0.0, 0.0, 0.0, 0.0]),            # alpha from the texel
])
def test_decode(fmt, raw, kind, want):
    assert decode(fmt, raw, kind) == want


def test_decode_nan():
    # half -> float drops the payload; same-width floats keep their bits
    x = decode(R16F, struct.pack("<H", 0xFC01), "float")[0]
    assert struct.pack("<f", x) == struct.pack("<I", 0x7FC00000)
    assert decode(R16F, struct.pack("<H", 0xFC01), "half")[0].bits == 0xFC01
    assert decode(R32F, struct.pack("<I", 0xFFA0BEEF), "float")[0].bits == 0xFFA0BEEF
    assert decode(R32F, struct.pack("<I", 0xFFA0BEEF), "half")[0] != decode(R32F, b"\0\0\0\0", "half")[0]


@pytest.mark.parametrize("fmt,vals,kind,want", [
    (R8U, [0.5], "float", b"\x80"),                       # 127.5 -> 128 (ties to even)
    (R8U, [_f32(0x3B008081)], "float", b"\x01"),         # x * 255 = 0.50000003: up (in fp32: 0)
    (R8U, [float("nan")], "float", b"\x00"),
    (R8U, [-3.0], "half", b"\x00"),
    (R8S, [-2.0], "float", b"\x81"),                      # clamped to -1 -> -127
    (R16U, [float("inf")], "float", b"\xff\xff"),
    (R16F, [65520.0], "float", b"\xff\x7b"),               # toward zero: 65504, not inf
    (R16F, [float("-inf")], "float", b"\x00\xfc"),
    (R16F, [float("nan")], "float", b"\x00\x7e"),
    (R16F, [1.0 + 2.0 ** -11 + 2.0 ** -20], "float", b"\x00\x3c"),   # rounds toward zero
    (RG8UI, [300, 0xFFFFFFFF], "uint", b"\xff\xff"),          # saturates
    (RGBA16SI, [0x80000000, 70000, 0xFFFFFFFE, 5], "int", struct.pack("<4h", -32768, 32767, -2, 5)),
])
def test_encode(fmt, vals, kind, want):
    assert encode(fmt, vals, kind) == want


# --------------------------------------------------------------------------- kernels

SRC = r"""
#include <metal_stdlib>
using namespace metal;
kernel void copy_ok(texture2d<float, access::read> src [[texture(0)]],
                    texture2d<float, access::write> dst [[texture(1)]],
                    device float* a [[buffer(0)]], device float* b [[buffer(1)]],
                    uint2 g [[thread_position_in_grid]]) {
  if (g.x >= dst.get_width() || g.y >= dst.get_height()) return;
  dst.write(src.read(g) * 2.0f, g);
}
kernel void copy_oob(texture2d<float, access::read> src [[texture(0)]],
                     texture2d<float, access::write> dst [[texture(1)]],
                     device float* a [[buffer(0)]], device float* b [[buffer(1)]],
                     uint2 g [[thread_position_in_grid]]) {
  dst.write(src.read(g) * 2.0f, g);
}
kernel void gather_idx(texture2d<uint, access::read> idx [[texture(0)]], device uint* raw [[buffer(0)]],
                       device const float* src [[buffer(1)]], device float* out [[buffer(2)]],
                       uint g [[thread_position_in_grid]]) {
  out[g] = src[idx.read(uint2(g, 0)).x];
}
kernel void reread_idx(texture2d<uint, access::read_write> t [[texture(0)]], device uint* raw [[buffer(0)]],
                       device const float* src [[buffer(1)]], device float* out [[buffer(2)]],
                       uint g [[thread_position_in_grid]]) {
  t.write(uint4(100), uint2(g, 0));
  out[g] = src[t.read(uint2(g, 0)).x];      // no fence: the write need not be visible
}
kernel void sample_idx(texture2d<float> t [[texture(0)]], sampler s [[sampler(0)]],
                       device const float* src [[buffer(1)]], device float* out [[buffer(2)]],
                       uint g [[thread_position_in_grid]]) {
  out[g] = src[uint(t.sample(s, float2(0.5f)).x * 100.0f)];
}
kernel void garbage_tex(texture2d<uint, access::write> t [[texture(0)]], device uint* raw [[buffer(0)]],
                        uint g [[thread_position_in_grid]], uint l [[thread_position_in_threadgroup]]) {
  threadgroup uint s[4];
  if (l < 2) s[l] = 7u;
  threadgroup_barrier(mem_flags::mem_threadgroup);
  if (s[l] == 7u) t.write(uint4(1), uint2(g, 0));     // s[2], s[3] are never written
}
kernel void tainted_write(texture2d<uint, access::write> t [[texture(0)]], device uint* raw [[buffer(0)]],
                          device const uint* gen [[buffer(1)]], device const float* src [[buffer(2)]],
                          device float* out [[buffer(3)]], uint g [[thread_position_in_grid]]) {
  if (gen[g] == 12345u) t.write(uint4(0), uint2(g, 0));
  out[g] = src[raw[g]];
}
kernel void poll_texel(texture2d<uint, access::write> t [[texture(0)]], device uint* raw [[buffer(0)]],
                       device uint* out [[buffer(1)]], uint g [[thread_position_in_grid]]) {
  if (g == 0) {
    for (uint i = 0; raw[i] == 0; i = (i + 1) & 1) out[i] = i;    // thread 1 writes raw[1]
  } else {
    t.write(uint4(1), uint2(g, 0));
  }
}
"""


@pytest.fixture(scope="module")
def ll():
    from airlean.air.compile import compile_metal
    return str(compile_metal(text=SRC))


def _tex(index, fmt, w, h, buffer=None, bpr=None):
    t = {"index": index, "type": 2, "pixel_format": fmt, "width": w, "height": h, "depth": 1,
         "mipmap_levels": 1, "array_length": 1}
    if buffer:
        t.update(buffer=buffer, buffer_offset=0, bytes_per_row=bpr)
    return t


def _buf(index, data, bid=""):
    return BufferBinding(index=index, length=len(data), data=bytes(data), data_valid=True, buffer_id=bid)


def _run(ll, kernel, grid, buffers, textures, tpg=None, **kw):
    from air_ref.parse import load_kernel
    from sem_ref import run_dispatch
    d = Dispatch(kernel=kernel, dispatch_kind="threads", grid=grid, threads_per_threadgroup=tpg or grid,
                 buffers=buffers, extra={"textures": textures},
                 origin="rec:pid=1 textures-bound(unsupported)")
    return run_dispatch(load_kernel(ll, kernel), d, tg_sample="all", **kw)


def _copy(ll, kernel):
    w, h, bpr = 6, 5, 32           # 6 floats a row, padded to 32 bytes
    src = struct.pack(f"<{bpr // 4 * h}f", *range(bpr // 4 * h))
    r = _run(ll, kernel, (8, 8, 1), [_buf(0, src, "s"), _buf(1, bytes(bpr * h), "d")],
             [_tex(0, R32F, w, h, "s", bpr), _tex(1, R32F, w, h, "d", bpr)])
    assert r.unsupported is None, r.unsupported
    out = struct.unpack(f"<{bpr // 4 * h}f", r.buffers_out[1])
    assert out == tuple(2.0 * x if x % 8 < w else 0.0 for x in range(bpr // 4 * h))
    return r


@pytest.mark.toolchain
def test_correct_kernel_gives_no_finding(ll):
    assert _copy(ll, "copy_ok").findings == []


@pytest.mark.toolchain
def test_out_of_range_write_is_suspect(ll):
    r = _copy(ll, "copy_oob")       # the grid is larger than the texture: the padding stays 0
    assert {(f.kind, f.tier) for f in r.findings} == {("oob-write", SUSPECT), ("oob-read", SUSPECT)}


@pytest.mark.toolchain
@pytest.mark.parametrize("backed,want", [(True, [("oob-read", DEFINITE)]), (False, [])])
def test_texel_as_index(ll, backed, want):
    """A buffer-backed texel is exact; the contents of any other texture are not recorded (the
    interpreter reads 0, tainted)."""
    idx = struct.pack("<4I", 0, 1, 2, 100)
    r = _run(ll, "gather_idx", (4, 1, 1),
             [_buf(0, idx, "i"), _buf(1, bytes(16)), _buf(2, bytes(16))],
             [_tex(0, 53, 4, 1, "i" if backed else None, 16)])
    assert [(f.kind, f.tier) for f in r.findings] == want


@pytest.mark.toolchain
def test_texel_written_in_the_launch_is_tainted(ll):
    r = _run(ll, "reread_idx", (4, 1, 1), [_buf(0, bytes(16), "i"), _buf(1, bytes(16)), _buf(2, bytes(16))],
             [_tex(0, 53, 4, 1, "i", 16)])
    assert [(f.kind, f.tier) for f in r.findings] == [("oob-read", SUSPECT)]
    assert r.buffers_out[0] == struct.pack("<4I", 100, 100, 100, 100)


@pytest.mark.toolchain
def test_garbage_branch_controlling_a_texture_write_is_reported(ll):
    r = _run(ll, "garbage_tex", (4, 1, 1), [_buf(0, bytes(16), "i")], [_tex(0, 53, 4, 1, "i", 16)])
    assert [f.kind for f in r.findings] == ["uninit-read"]


@pytest.mark.toolchain
def test_texture_write_under_a_tainted_branch_taints_its_buffer(ll):
    """The write is not taken here, but other values of gen take it: raw[g] is not exact."""
    r = _run(ll, "tainted_write", (4, 1, 1),
             [_buf(0, struct.pack("<4I", 0, 1, 2, 100), "i"),
              BufferBinding(index=1, length=16, data=None, data_valid=False), _buf(2, bytes(16)),
              _buf(3, bytes(16))], [_tex(0, 53, 4, 1, "i", 16)])
    assert [(f.kind, f.tier) for f in r.findings] == [("oob-read", SUSPECT)]


@pytest.mark.toolchain
def test_poll_of_a_texture_backed_buffer_is_not_proven_infinite(ll):
    r = _run(ll, "poll_texel", (4, 1, 1), [_buf(0, bytes(16), "i"), _buf(1, bytes(16))],
             [_tex(0, 53, 4, 1, "i", 16)], max_steps_per_thread=2000)
    assert [(f.kind, f.tier) for f in r.findings] == [("nonterminating", SUSPECT)]


def test_inexact_texel_read_arms_the_multi_fill_net():
    from types import SimpleNamespace

    from sem_ref.state import Alloc
    from sem_ref.texture import Texture
    a = Alloc(1, 16, 1, "raw", "buffer", bytearray(16), bytearray([1, 1, 1, 1, 2, 2, 2, 2]) + bytearray(8))
    tex = Texture(0, "t", _tex(0, 53, 4, 1, "i", 16))
    tex.back, tex.snap = (a, 0, 16), bytes(16)
    M = SimpleNamespace(read_tainted=False)
    assert tex.read(M, (0, 0, 0, 0, 0), "uint")[1] == 0 and not M.read_tainted
    assert tex.read(M, (1, 0, 0, 0, 0), "uint")[1] == 1 and M.read_tainted


@pytest.mark.toolchain
def test_sampled_value_is_approximate(ll):
    r = _run(ll, "sample_idx", (1, 1, 1), [_buf(1, bytes(16)), _buf(2, bytes(16))], [_tex(0, RGBA8U, 4, 4)])
    assert r.unsupported is None and all(f.tier == SUSPECT for f in r.findings)


@pytest.mark.toolchain
@pytest.mark.parametrize("tex", [_tex(0, 999, 4, 1, "i", 16), {"index": 0}])
def test_unmodelled_texture_stops(ll, tex):
    """An unknown pixel format is not modelled; a Metal 4 argument table records only the index."""
    r = _run(ll, "gather_idx", (4, 1, 1), [_buf(0, bytes(16), "i"), _buf(1, bytes(16)), _buf(2, bytes(16))],
             [tex])
    assert r.unsupported and r.findings == []


def test_textures_bound_does_not_stop_the_interpreter():
    assert not_interpreted("rec:pid=1 textures-bound(unsupported)") == []
    assert not_interpreted("rec:pid=1 mtl4 textures-bound(unsupported) argument-table-resource(unsupported)") \
        == ["argument-table-resource(unsupported)"]


@pytest.mark.toolchain
def test_pipeline_analyses_a_texture_launch():
    """A recorded launch with textures bound is analysed; the interpreter's out-of-bounds read
    through a texel of the buffer texture is DEFINITE, as Lean's taint monitor says (its witness
    replay confirms it too: tests/lean/test_lean_texture.py)."""
    from airlean.engine.pipeline import analyze_dispatch
    d = Dispatch(kernel="gather_idx", library_kind="source", source=SRC, dispatch_kind="threads",
                 grid=(4, 1, 1), threads_per_threadgroup=(4, 1, 1),
                 buffers=[_buf(0, struct.pack("<4I", 0, 1, 2, 100), "i"), _buf(1, bytes(16)), _buf(2, bytes(16))],
                 extra={"textures": [_tex(0, 53, 4, 1, "i", 16)]}, origin="rec:pid=1 textures-bound(unsupported)")
    rep = analyze_dispatch(d, None)
    assert rep.unsupported is None
    (f,) = [f for f in rep.findings if f.kind == "oob-read"]
    assert f.tier == DEFINITE and f.details["lean_monitor"] == DEFINITE, f.details
