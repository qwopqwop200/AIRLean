"""MLX workloads that exercise code paths with bugs fixed upstream AFTER mlx 0.32.4.

Each entry is (name, upstream PR, python code). The code only *calls MLX* the way the PR's
issue/test does; it does not tell the analyser what is wrong. The recorder captures the
dispatches, and the analyser must find the bug on its own.

The installed mlx 0.32.4 (tag date 2026-10-14) contains all of these bugs.
"""

PRELUDE = """
import mlx.core as mx
import numpy as np
mx.set_default_device(mx.gpu)
def ready(*a):
    mx.eval(*a); mx.synchronize()
"""

WORKLOADS = [
    # layer_norm single-row kernel: n = axis_size - lid*N_READS goes negative for threads
    # past the end of the row; the fill loop then writes past a thread-local array.
    ("layer_norm_short_rows", 4772, """
for d in (16, 64, 264):
    x = mx.random.normal((4, d)).astype(mx.float16); w = mx.ones((d,), mx.float16); b = mx.zeros((d,), mx.float16)
    ready(x, w, b)
    y = mx.fast.layer_norm(x, w, b, 1e-5); ready(y)
"""),
    ("layer_norm_short_rows_vjp", 4772, """
d = 16
x = mx.random.normal((4, d)); w = mx.ones((d,)); b = mx.zeros((d,))
ready(x, w, b)
f = lambda x, w, b: mx.fast.layer_norm(x, w, b, 1e-5).sum()
g = mx.grad(f, argnums=(0, 1, 2))(x, w, b); ready(*g)
"""),
    # FFT: last threadgroup holds fewer rows; load/write clamp to a full tile.
    ("fft_partial_threadgroup", 4740, """
x = mx.array((np.random.default_rng(0).standard_normal((5, 41))
              + 1j * np.random.default_rng(1).standard_normal((5, 41))).astype(np.complex64))
ready(x)
y = mx.fft.fft(x); ready(y)
z = mx.fft.ifft(x); ready(z)
"""),
    # strided scan over a sliced axis reads/writes past the data.
    ("cumsum_sliced_axis", 4430, """
for n, off in ((64, 63), (512, 400)):
    base = mx.arange(1, n + 1, dtype=mx.float32).reshape(1, n)
    ready(base)
    y = mx.cumsum(base[:, off:], axis=0); ready(y)
"""),
    # large-filter conv loader with flip checks unflipped coordinates (input VJP).
    ("conv1d_large_filter_input_grad", 4750, """
length, channels = 65, 16
for size in (17, 32):
    padding = size // 2
    out_length = length + 2 * padding - size + 1
    x = mx.ones((1, length, channels)); w = mx.ones((channels, size, channels))
    ct = mx.ones((1, out_length, channels)); ready(x, w, ct)
    _, (dx,) = mx.vjp(lambda a: mx.conv1d(a, w, padding=padding), (x,), (ct,)); ready(dx)
"""),
    # conv2d partial output-channel tiles read past the weights.
    ("conv2d_partial_out_channels", 4653, """
for O in (32, 48):
    x = mx.random.normal((1, 1, 9601, 128)); w = mx.random.normal((O, 1, 7, 128))
    ready(x, w)
    y = mx.conv2d(x, w, stride=(1, 1), padding=(0, 3)); ready(y)
"""),
    # multi-block sort: partition row stride differs from what merge reads (>2,095,104 per row).
    ("sort_multiblock_rows", 4807, """
x = mx.random.uniform(shape=(2, 2_100_000)); ready(x)
y = mx.sort(x, axis=1); ready(y)
"""),
    # shifts by >= bit width.
    ("shift_by_width", 4694, """
a = mx.array([1, 2, -3, 5, -5], dtype=mx.int32); s = mx.array([32, 33, 32, 31, 40], dtype=mx.int32)
ready(a, s)
y = mx.right_shift(a, s); z = mx.left_shift(a, s); ready(y, z)
"""),
    # rows past 2^27: one threadgroup per row in one long grid passes 2^32 threads.
    ("softmax_many_rows", 4717, """
x = mx.zeros(((1 << 27) + 64, 4), dtype=mx.float16); ready(x)
y = mx.softmax(x, axis=-1); ready(y)
"""),
    # expm1 argument reduction accuracy (numeric).
    ("expm1_accuracy", 4780, """
x = mx.array(np.linspace(-1.0, 1.0, 4097, dtype=np.float32)); ready(x)
y = mx.expm1(x); ready(y)
"""),
]

# Bugs whose fix is already IN 0.32.4: must produce no finding on 0.32.4 (negative controls).
CONTROLS = [
    ("layer_norm_long_rows", 2340, """
x = mx.random.normal((8, 4096)); w = mx.ones((4096,)); b = mx.zeros((4096,)); ready(x, w, b)
y = mx.fast.layer_norm(x, w, b, 1e-5); ready(y)
"""),
    ("softmax_rows", 2213, """
for d in (7, 256, 4097):
    x = mx.random.normal((3, d)); ready(x)
    y = mx.softmax(x, axis=-1); z = mx.logsumexp(x, axis=-1); ready(y, z)
"""),
    ("rms_norm_rows", 0, """
for d in (16, 1024, 4100):
    x = mx.random.normal((5, d)); w = mx.ones((d,)); ready(x, w)
    y = mx.fast.rms_norm(x, w, 1e-5); ready(y)
"""),
    ("binary_elementwise", 0, """
a = mx.random.normal((1000, 33)); b = mx.random.normal((33,)); ready(a, b)
y = a + b; z = a - b; ready(y, z)
"""),
    ("reductions", 4437, """
x = mx.random.normal((37, 129, 5)); ready(x)
ys = [x.sum(0), x.sum(1), x.max(2), x.argmax(1), x.mean()]; ready(*ys)
"""),
]


def script(code: str) -> str:
    return PRELUDE + code
