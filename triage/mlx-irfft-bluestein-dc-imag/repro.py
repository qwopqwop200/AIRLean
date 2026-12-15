"""MLX: GPU irfft keeps the imaginary part of the DC bin for Bluestein sizes, so the gradient of
rfft is wrong on the GPU for those sizes.

irfft(X, n) of a half spectrum whose X[0] (and, for even n, X[n/2]) has a non-zero imaginary
part must ignore those imaginary parts (NumPy, PyTorch, MLX CPU and MLX GPU for most n do). On
the GPU, for the lengths n <= 2048 that use the in-kernel Bluestein algorithm (n has a prime
factor p > 13 with p - 1 not 2/3/5/7/11/13-smooth: 47, 59, 83, 94, 103, ...), Im(X[0]) leaks
into the output. FFT::vjp of rfft is irfft(cotangent * mask) * n, and the cotangent of a real
loss generally has Im(ct[0]) != 0, so mx.grad through mx.fft.rfft is wrong for those n.

Run: python repro.py
Exit status (airlean/repro/contract.py): 1 if a check has a GPU error above 1e-3 while the CPU
stream's is below 1e-5.
"""
import pathlib, sys
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parents[2]))
try:
    from airlean.repro.contract import need, reproduced
except ImportError as e:   # not run from an AIRLean checkout: exit 2, never 1
    print(f"CANNOT RUN: {e}", flush=True)
    sys.exit(2)

mx = need("mlx.core")
import numpy as np

print("mlx", mx.__version__)
rng = np.random.default_rng(0)
hits, worst = [], 0.0   # checks wrong on the GPU only; the largest GPU error


def note(label, gpu, cpu):
    global worst
    worst = max(worst, gpu)
    if gpu > 1e-3 and cpu < 1e-5:
        hits.append(f"{label}: gpu {gpu:.2e}, cpu {cpu:.2e}")

# 1) forward irfft with a complex DC bin (e.g. after multiplying a spectrum by a complex filter)
for n in (46, 47, 94, 101, 103):
    m = n // 2 + 1
    X = (rng.standard_normal((2, m)) + 1j * rng.standard_normal((2, m))).astype(np.complex64)
    ref = np.fft.irfft(X.astype(np.complex128), n=n)
    out = {}
    for dev in (mx.gpu, mx.cpu):
        out[dev] = np.array(mx.fft.irfft(mx.array(X), n=n, stream=dev))
    err = {d: np.abs(o - ref).max() / np.abs(ref).max() for d, o in out.items()}
    print(f"irfft n={n:3d}: max rel error vs NumPy  gpu {err[mx.gpu]:.2e}  cpu {err[mx.cpu]:.2e}")
    note(f"irfft n={n}", err[mx.gpu], err[mx.cpu])

# 2) gradient of a real loss through rfft (Fourier-layer style: complex spectral weight)
for n in (100, 103, 47):
    x = rng.standard_normal((2, n)).astype(np.float32)
    m = n // 2 + 1
    W = (rng.standard_normal(m) + 1j * rng.standard_normal(m)).astype(np.complex64)
    t = rng.standard_normal((2, n)).astype(np.float32)

    # loss(x) = sum(irfft(rfft(x) * W, n) * t); its gradient is linear in t: dL/dx = A^T t
    # float64 reference: build A column by column with NumPy
    A = np.stack([np.fft.irfft(np.fft.rfft(e) * W.astype(np.complex128), n=n) for e in np.eye(n)], 1)
    ref = np.einsum('bj,jk->bk', t.astype(np.float64), A)
    g = {}
    for dev in (mx.gpu, mx.cpu):
        with mx.stream(dev):
            f = lambda x: (mx.fft.irfft(mx.fft.rfft(x) * mx.array(W), n=n) * mx.array(t)).sum()
            g[dev] = np.array(mx.grad(f)(mx.array(x)))
    err = {d: np.abs(v - ref).max() / np.abs(ref).max() for d, v in g.items()}
    print(f"grad through rfft/irfft, n={n:3d}: max rel error vs float64  gpu {err[mx.gpu]:.2e}  cpu {err[mx.cpu]:.2e}")
    note(f"grad n={n}", err[mx.gpu], err[mx.cpu])

# 3) the simplest form: d/dx sum(Im(rfft(x))) on the GPU vs CPU (exact answer: -sum_k sin(2 pi j k / n))
for n in (64, 103):
    x = mx.array(rng.standard_normal(n).astype(np.float32))
    j, k = np.arange(n)[:, None], np.arange(n // 2 + 1)[None]
    ref = -np.sin(2 * np.pi * j * k / n).sum(1)
    e = {}
    for dev in (mx.gpu, mx.cpu):
        with mx.stream(dev):
            gi = np.array(mx.grad(lambda x: mx.imag(mx.fft.rfft(x)).sum())(x))
        e[dev] = float(np.abs(gi - ref).max())
        print(f"grad sum(imag(rfft(x))), n={n:3d}, {str(dev):16s}: max abs error {e[dev]:.2e}")
    note(f"grad sum(imag(rfft)) n={n}", e[mx.gpu], e[mx.cpu])

reproduced(bool(hits), observed="; ".join(hits) or f"largest gpu error {worst:.2e}",
           expected="gpu error of the order of the cpu stream's (< 1e-5) for every n")
