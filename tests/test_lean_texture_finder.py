"""Textures in the Lean stage B finder (lean/AIRLean/Sem/Texture.lean): every
launch of tests/test_sem_texture.py is decided by Lean with the interpreter's findings (message,
details, tier), and the texels a launch writes are the interpreter's, format by format. Needs
`lake` and the Metal compiler (markers lean, toolchain)."""
from __future__ import annotations

import struct

import pytest

from airlean import leanstageb
from airlean.dispatch import BufferBinding, Dispatch
from air_ref import air_file
from test_leanstageb import _view
from test_sem_texture import R8S, R8U, R16F, R16U, R32F, RGBA8U, RGBA16SI, SRC, _buf, _tex

pytestmark = [pytest.mark.lean, pytest.mark.toolchain]


@pytest.fixture(scope="module", autouse=True)
def built():
    leanstageb.ready()


@pytest.fixture(scope="module")
def ll():
    from airlean.air.compile import compile_metal
    return str(compile_metal(text=SRC + CONV))


def _both(ll, kernel, grid, buffers, textures, tpg=None, **kw):
    """The interpreter's result and the Lean engine's."""
    from air_ref.parse import load_kernel
    from sem_ref import run_dispatch
    d = Dispatch(kernel=kernel, dispatch_kind="threads", grid=grid, threads_per_threadgroup=tpg or grid,
                 buffers=buffers, extra={"textures": textures},
                 origin="rec:pid=1 textures-bound(unsupported)")
    m = load_kernel(ll, kernel)
    return (run_dispatch(m, d, tg_sample="all", **kw),
            leanstageb.run_dispatch(air_file(m), d, tg_sample="all", **kw))


def _copy_bufs():
    w, h, bpr = 6, 5, 32
    src = struct.pack(f"<{bpr // 4 * h}f", *range(bpr // 4 * h))
    return ((8, 8, 1), [_buf(0, src, "s"), _buf(1, bytes(bpr * h), "d")],
            [_tex(0, R32F, w, h, "s", bpr), _tex(1, R32F, w, h, "d", bpr)])


IDX = struct.pack("<4I", 0, 1, 2, 100)

# the launches of tests/test_sem_texture.py: (kernel, grid, buffers, textures, keywords)
LAUNCHES = {
    "copy_ok": ("copy_ok", *_copy_bufs(), {}),
    "copy_oob": ("copy_oob", *_copy_bufs(), {}),
    "gather_backed": ("gather_idx", (4, 1, 1), [_buf(0, IDX, "i"), _buf(1, bytes(16)), _buf(2, bytes(16))],
                      [_tex(0, 53, 4, 1, "i", 16)], {}),
    "gather_unbacked": ("gather_idx", (4, 1, 1), [_buf(0, IDX, "i"), _buf(1, bytes(16)), _buf(2, bytes(16))],
                        [_tex(0, 53, 4, 1)], {}),
    "reread": ("reread_idx", (4, 1, 1), [_buf(0, bytes(16), "i"), _buf(1, bytes(16)), _buf(2, bytes(16))],
               [_tex(0, 53, 4, 1, "i", 16)], {}),
    "garbage": ("garbage_tex", (4, 1, 1), [_buf(0, bytes(16), "i")], [_tex(0, 53, 4, 1, "i", 16)], {}),
    "tainted_write": ("tainted_write", (4, 1, 1),
                      [_buf(0, IDX, "i"), BufferBinding(index=1, length=16, data=None, data_valid=False),
                       _buf(2, bytes(16)), _buf(3, bytes(16))], [_tex(0, 53, 4, 1, "i", 16)], {}),
    "sample": ("sample_idx", (1, 1, 1), [_buf(1, bytes(16)), _buf(2, bytes(16))], [_tex(0, RGBA8U, 4, 4)], {}),
    "pipeline": ("gather_idx", (4, 1, 1), [_buf(0, IDX, "i"), _buf(1, bytes(16)), _buf(2, bytes(16))],
                 [_tex(0, 53, 4, 1, "i", 16)], {}),
}


@pytest.mark.parametrize("name", LAUNCHES)
def test_lean_decides_texture_launches(ll, name):
    kernel, grid, bufs, texs, kw = LAUNCHES[name]
    want, got = _both(ll, kernel, grid, bufs, texs, **kw)
    assert want.unsupported is None, want.unsupported
    assert not (got.unsupported or "").startswith(leanstageb.NOT_TAKEN), got.unsupported
    assert _view(got) == _view(want)
    assert got.threadgroups_run == want.threadgroups_run and got.steps == want.steps


def test_spin_wait_on_a_texture_backed_buffer(ll):
    """A spin-wait on a buffer a texture write changes: parked, then run on past its step budget,
    and not proven infinite, since the write reaches the polled buffer (`loops._wkey`)."""
    want, got = _both(ll, "poll_texel", (4, 1, 1), [_buf(0, bytes(16), "i"), _buf(1, bytes(16))],
                      [_tex(0, 53, 4, 1, "i", 16)], max_steps_per_thread=2000)
    assert not (got.unsupported or "").startswith(leanstageb.NOT_TAKEN), got.unsupported
    assert _view(got) == _view(want) and [f.kind for f in want.findings] == ["nonterminating"]


@pytest.mark.parametrize("tex", [_tex(0, 80, 4, 1, "i", 16), {"index": 0}], ids=["bgra8", "index-only"])
def test_unmodelled_texture_is_not_analysed(ll, tex):
    want, got = _both(ll, "gather_idx", (4, 1, 1), [_buf(0, bytes(16), "i"), _buf(1, bytes(16)), _buf(2, bytes(16))],
                      [tex])
    assert want.unsupported and got.unsupported.startswith(leanstageb.NOT_TAKEN), got.unsupported
    assert _view(got) == _view(want) == []


def test_uninit_coordinate_and_value(ll):
    want, got = _both(ll, "coord_uninit", (4, 1, 1), [_buf(0, bytes(16), "i")], [_tex(0, 53, 4, 1, "i", 16)])
    assert not (got.unsupported or "").startswith(leanstageb.NOT_TAKEN), got.unsupported
    # PR #133 added intra-threadgroup texture-race detection to Lean (not in legacy sem_ref).
    tex_races = [f for f in got.findings if f.details.get("texture_race")]
    assert tex_races
    non_tr = [r for r in _view(got) if not r[-1].get("texture_race")]
    assert non_tr == _view(want)
    assert {f.details["use"].split(" of ")[0] for f in want.findings} == {
        "texture coordinate", "value stored to texture(0) 't'"}


def test_array_queries_and_slices(ll):
    t = {**_tex(0, R8U, 4, 3), "type": 3, "mipmap_levels": 2, "array_length": 2}
    want, got = _both(ll, "array_query", (4, 1, 1), [_buf(0, bytes(16))], [t])
    assert not (got.unsupported or "").startswith(leanstageb.NOT_TAKEN), got.unsupported
    assert _view(got) == _view(want)
    assert {f.kind for f in want.findings} >= {"oob-read", "oob-write"}


# --------------------------------------------------------------------------- conversions

CONV = r"""
kernel void conv_f(texture2d<float, access::read> src [[texture(0)]],
                   texture2d<float, access::write> dst [[texture(1)]],
                   device uchar* a [[buffer(0)]], device uchar* b [[buffer(1)]],
                   uint2 g [[thread_position_in_grid]]) {
  dst.write(src.read(g) * 1.5f - 0.25f, g);
}
kernel void conv_h(texture2d<half, access::read> src [[texture(0)]],
                   texture2d<half, access::write> dst [[texture(1)]],
                   device uchar* a [[buffer(0)]], device uchar* b [[buffer(1)]],
                   uint2 g [[thread_position_in_grid]]) {
  dst.write(src.read(g) * 3.0h, g);
}
kernel void coord_uninit(texture2d<uint, access::write> t [[texture(0)]], device uint* raw [[buffer(0)]],
                         uint g [[thread_position_in_grid]], uint l [[thread_position_in_threadgroup]]) {
  threadgroup uint s[4], v[4];
  if (l < 2) { s[l] = l; v[l] = l; }
  threadgroup_barrier(mem_flags::mem_threadgroup);
  t.write(uint4(v[l]), uint2(s[l], 0));      // s[2], s[3], v[2], v[3] are never written
}
kernel void array_query(texture2d_array<float, access::read> t [[texture(0)]], device uint* out [[buffer(0)]],
                        uint g [[thread_position_in_grid]]) {
  out[t.get_width(g) - 1] = t.get_array_size() + t.get_num_mip_levels();   // no level 2: width 0
  out[uint(t.read(uint2(g, 1), g % 3, g % 2).x) + g] = 1;                 // slice 2 of 2
}
kernel void conv_i(texture2d<int, access::read> src [[texture(0)]],
                   texture2d<int, access::write> dst [[texture(1)]],
                   device uchar* a [[buffer(0)]], device uchar* b [[buffer(1)]],
                   uint2 g [[thread_position_in_grid]]) {
  dst.write(src.read(g) * 300 - 7, g);
}
"""

BPP = {R8U: 1, R8S: 1, R16U: 2, R16F: 2, R32F: 4, RGBA8U: 4, RGBA16SI: 8}


def _src(fmt, n):
    """`n` texels of `fmt` over its whole range (no NaN)."""
    if fmt == R16F:
        return b"".join(struct.pack("<H", (i * 2621 + 3) & 0xFFFF if ((i * 2621 + 3) & 0x7C00) != 0x7C00
                                    else 0x7BFF) for i in range(n))
    if fmt == R32F:
        return b"".join(struct.pack("<f", (i - n / 2) * 1e-3 * (1 << (i % 17))) for i in range(n))
    return bytes((i * 37 + 11) & 0xFF for i in range(n * BPP[fmt]))


@pytest.mark.parametrize("kernel,sfmt,dfmt", [
    ("conv_f", R8U, R8S), ("conv_f", R8S, R16U), ("conv_f", R16U, R16F), ("conv_f", R16F, R8U),
    ("conv_f", R32F, R16F), ("conv_f", RGBA8U, RGBA8U), ("conv_f", R16F, R32F),
    ("conv_h", R16F, R16F), ("conv_h", R8S, R32F), ("conv_h", R32F, R16U),
    ("conv_i", RGBA16SI, RGBA16SI),
])
def test_written_texels_are_the_interpreters(ll, monkeypatch, kernel, sfmt, dfmt):
    """The bytes a texture write stores, from a converted read (`texture.decode`, `encode`), are
    the interpreter's bit for bit."""
    w, h = 16, 16
    src = _src(sfmt, w * h)
    seen = []
    ask = leanstageb._lean.ask

    def spy(case, timeout, *a):
        import json
        p = case / "launch.json"
        j = json.loads(p.read_text())
        if isinstance(j.get("case"), dict):
            j["case"].pop("no_memory", None)
            p.write_text(json.dumps(j))
        r = ask(case, timeout, *a)
        seen.append(r)
        return r
    monkeypatch.setattr(leanstageb._lean, "ask", spy)
    want, got = _both(ll, kernel, (w, h, 1), [_buf(0, src, "s"), _buf(1, bytes(w * h * BPP[dfmt]), "d")],
                      [_tex(0, sfmt, w, h, "s", w * BPP[sfmt]), _tex(1, dfmt, w, h, "d", w * BPP[dfmt])],
                      tpg=(16, 4, 1))
    assert not (got.unsupported or "").startswith(leanstageb.NOT_TAKEN), got.unsupported
    assert _view(got) == _view(want)
    r = seen[-1]
    k = next(k for idx, k, *_ in r["setup"]["bindings"] if idx == 1)
    assert bytes.fromhex(r["memory"][str(k)]) == want.buffers_out[1]
