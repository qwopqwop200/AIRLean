"""Texture read / write conversions of the interpreter against the GPU, bit-exact, for every pixel
format in sem_ref.texture.FORMATS and every shader type it allows.

A 2D texture made from a buffer (its bytes are the texels, row-linear) is read into a buffer
and written from a buffer by the same AIR on the GPU (airlean.gpu.runner binds it) and in the
interpreter. Texels: all 8-bit values, all 16-bit values for single-channel formats (a sample
for two and four channels), float32 edge values; written values: float32 edge values and the
rounding boundaries of every 8/16-bit unorm/snorm level, all halves (a sample for more than one
channel), integer edge values. Measured facts: docs/apple-gpu.md 8.
"""
from __future__ import annotations

import numpy as np
import pytest
from air_ref.parse import load_kernel
from conftest import require_gpu_result
from sem_ref import run_dispatch
from sem_ref.texture import COMPATIBLE, FORMATS

from airlean.air.compile import compile_metal
from airlean.dispatch import BufferBinding, Dispatch

pytestmark = [pytest.mark.gpu, pytest.mark.toolchain]

runner = pytest.importorskip("airlean.gpu.runner")

TYPES = {"float": ("float4", np.float32), "half": ("half4", np.float16),
         "int": ("int4", np.int32), "uint": ("uint4", np.uint32)}
SRC = "#include <metal_stdlib>\nusing namespace metal;\n" + "".join(f"""
kernel void rd_{t}(texture2d<{t}, access::read> tx [[texture(0)]], device uchar* raw [[buffer(0)]],
                  device {v}* o [[buffer(1)]], uint2 g [[thread_position_in_grid]]) {{
  o[g.y * tx.get_width() + g.x] = tx.read(g);
}}
kernel void wr_{t}(texture2d<{t}, access::write> tx [[texture(0)]], device uchar* raw [[buffer(0)]],
                  device const {v}* o [[buffer(1)]], uint2 g [[thread_position_in_grid]]) {{
  tx.write(o[g.y * tx.get_width() + g.x], g);
}}""" for t, (v, _) in TYPES.items())
W = 64
RNG = np.random.default_rng(12)


@pytest.fixture(scope="module")
def ll():
    return str(compile_metal(text=SRC))


def _f32_edges():
    s = np.array([0.0, -0.0, 1.0, -1.0, np.inf, -np.inf, 0.5, -0.5, 2.0, 1e-40, -1e-40, 65504.0,
                  65520.0, 65519.99, 1e30, -1e30, 6e-8, 3e-8, 6.1e-5, 6.09e-5], np.float32).view(np.uint32)
    nans = np.array([0x7FC00000, 0x7FC12345, 0xFFA0BEEF, 0x7F800001, 1, 0x80000001, 0x7FFFFF], np.uint32)
    b = []
    for top in (255, 127, 65535, 32767):
        k = np.arange(-top, top + 1) if top < 1000 else RNG.integers(-top, top, 600)
        x = ((k + 0.5) / top).astype(np.float32)
        b += [x, np.nextafter(x, np.float32(np.inf)), np.nextafter(x, np.float32(-np.inf)), (k / top).astype(np.float32)]
    with np.errstate(invalid="ignore"):
        halves = RNG.integers(0, 1 << 16, 2000).astype(np.uint16).view(np.float16).astype(np.float32).view(np.uint32)
    return np.concatenate([s, nans, np.concatenate(b).view(np.uint32), halves, halves + 0x1000,
                           RNG.integers(0, 1 << 32, 1000, dtype=np.uint64).astype(np.uint32)])


def _i32_edges():
    s = [0, 1, 127, 128, 255, 256, 32767, 32768, 65535, 65536, 0x7FFFFFFF, 0x80000000, 0xFFFFFFFF,
         0xFFFFFF80, 0xFFFFFF7F, 0xFFFF8000, 0xFFFF7FFF]
    return np.concatenate([np.array(s, np.uint32), RNG.integers(0, 1 << 32, 300, dtype=np.uint64).astype(np.uint32)])


def _texels(nch, bits, kind):
    if bits == 8:
        pat = np.arange(256, dtype=np.uint32)
    elif bits == 16:
        pat = np.arange(1 << 16, dtype=np.uint32) if nch == 1 else RNG.integers(0, 1 << 16, 4096, dtype=np.uint32)
    else:
        pat = _f32_edges() if kind == "float" else _i32_edges()
    return pat


def _inputs(kind, nch):
    if kind == "float":
        return _f32_edges()
    if kind == "half":
        return np.arange(1 << 16, dtype=np.uint32) if nch == 1 else RNG.integers(0, 1 << 16, 4096, dtype=np.uint32)
    return _i32_edges()


def _rows(n):
    return (n + W - 1) // W


def _both(ll, kernel, fmt, h, raw, io):
    nch, _, bits = FORMATS[fmt]
    bpr = (W * nch * bits // 8 + 15) // 16 * 16
    d = Dispatch(kernel=kernel, dispatch_kind="threads", grid=(W, h, 1), threads_per_threadgroup=(W, 1, 1),
                 buffers=[BufferBinding(index=0, length=len(raw), data=raw, data_valid=True, buffer_id="tex"),
                          BufferBinding(index=1, length=len(io), data=io, data_valid=True)],
                 extra={"textures": [{"index": 0, "type": 2, "pixel_format": fmt, "width": W, "height": h,
                                      "depth": 1, "mipmap_levels": 1, "array_length": 1, "buffer": "tex",
                                      "buffer_offset": 0, "bytes_per_row": bpr}]})
    g = runner.run_on_gpu(d, code=ll, isolate=False)
    require_gpu_result(g)
    r = run_dispatch(load_kernel(ll, kernel), d, tg_sample="all")
    assert r.unsupported is None, r.unsupported
    assert r.findings == []
    return g, r


# sRGB formats apply hardware sRGB-to-linear transfer and forbid shader write; depth formats
# require MTLStorageModePrivate (cannot be buffer-backed).
_LINEAR_COLOR_FORMATS = [
    f for f in sorted(FORMATS) if f not in (11, 31, 71, 81, 250, 252)
]


@pytest.mark.parametrize("fmt", _LINEAR_COLOR_FORMATS)
def test_read_write_bit_exact(ll, fmt):
    nch, k, bits = FORMATS[fmt]
    bpp = nch * bits // 8
    for t in COMPATIBLE[k]:
        isz = np.dtype(TYPES[t][1]).itemsize
        # read: channel j holds the pattern rotated by 7j
        pat = _texels(nch, bits, t)
        h = _rows(len(pat))
        tex = np.zeros((h * W, nch), np.uint32)
        tex[:len(pat)] = np.stack([np.roll(pat, 7 * j) for j in range(nch)], 1)
        tex = tex.astype({8: np.uint8, 16: np.uint16, 32: np.uint32}[bits])
        bpr = (W * bpp + 15) // 16 * 16
        raw = np.zeros((h, bpr), np.uint8)
        raw[:, :W * bpp] = tex.reshape(h, -1).view(np.uint8)
        g, r = _both(ll, f"rd_{t}", fmt, h, raw.tobytes(), bytes(h * W * 4 * isz))
        assert r.buffers_out[1] == g.buffers_out[1], f"read {fmt} as {t}"
        # write: component j holds the inputs rotated by 5j
        vals = _inputs(t, nch)
        h = _rows(len(vals))
        inp = np.zeros((h * W, 4), np.uint32)
        inp[:len(vals)] = np.stack([np.roll(vals, 5 * j) for j in range(4)], 1)
        inp = inp.astype(np.uint16) if isz == 2 else inp
        g, r = _both(ll, f"wr_{t}", fmt, h, bytes(h * bpr), inp.tobytes())
        assert r.buffers_out[0] == g.buffers_out[0], f"write {fmt} from {t}"
