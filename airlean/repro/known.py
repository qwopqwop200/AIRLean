"""User-visible reproduction of bugs AIRLean found, against the INSTALLED libraries.

An AIRLean finding says the kernel does something undefined (out-of-bounds access, race...).
This module checks whether that actually hurts a user of the public API on this machine:
wrong values, memory next to the output being overwritten, nondeterministic results, or a
large slowdown. Each check runs in its own process and returns a verdict:

  REPRODUCED      the symptom was observed through the public API
  NOT-OBSERVED    the API result looked correct in this run (the UB is real but silent here)
  ERROR           the script failed
"""
from __future__ import annotations

import json
import subprocess
import sys
import textwrap

CHECKS: dict = {}


def check(name, lib, ref):
    def deco(code):
        CHECKS[name] = (lib, ref, textwrap.dedent(code))
        return code
    return deco


# Each snippet must print one JSON line: {"reproduced": bool, "evidence": str}

check("mlx_fft_partial_threadgroup", "mlx", "ml-explore/mlx#4740")("""
import mlx.core as mx, numpy as np, json
rng = np.random.default_rng(0)
hits = 0; tries = 0; wrong = 0
for transform in (mx.fft.fft, mx.fft.ifft):
    x = mx.array((rng.standard_normal((5, 41)) + 1j*rng.standard_normal((5, 41))).astype(np.complex64)); mx.eval(x)
    for _ in range(10):
        mx.clear_cache()
        probe = mx.zeros((5, 41), dtype=mx.complex64); mx.eval(probe); del probe   # free a slot of the output size
        out_like = None
        y = transform(x)
        victim = mx.arange(1000, 1441, dtype=mx.int32)                            # placed right after the output
        mx.eval(victim)
        y = transform(x); mx.eval(y)
        tries += 1
        v = np.array(victim)
        if not np.array_equal(v, np.arange(1000, 1441, dtype=np.int32)):
            hits += 1
        ref = (np.fft.fft if transform is mx.fft.fft else np.fft.ifft)(np.array(x), axis=-1)
        if not np.allclose(np.array(y), ref, atol=1e-3, rtol=1e-3):
            wrong += 1
print(json.dumps({"reproduced": hits > 0, "evidence": f"neighbouring array overwritten in {hits}/{tries} trials; wrong FFT values in {wrong}/{tries}"}))
""")

check("mlx_cumsum_sliced_axis", "mlx", "ml-explore/mlx#4430")("""
import mlx.core as mx, numpy as np, json
hits = []
for n, off in ((64, 63), (512, 400)):
    for _ in range(5):
        base = mx.arange(1, n + 1, dtype=mx.float32).reshape(1, n)
        canaries = [mx.zeros((16,)) + i for i in range(12)]
        mx.eval(base, *canaries)
        before = [np.array(c) for c in [base] + canaries]
        y = mx.cumsum(base[:, off:], axis=0); mx.eval(y)
        after = [np.array(c) for c in [base] + canaries]
        changed = sum(not np.array_equal(b, a) for b, a in zip(before, after))
        wrongv = not np.allclose(np.array(y), np.cumsum(before[0][:, off:], axis=0))
        if changed or wrongv:
            hits.append((n, off, changed, wrongv))
print(json.dumps({"reproduced": bool(hits), "evidence": f"(n, off, arrays clobbered, wrong result): {hits[:4]}" if hits else "no clobbered arrays, results correct in 10 trials"}))
""")

check("mlx_conv1d_large_filter_input_grad", "mlx", "ml-explore/mlx#4750")("""
import mlx.core as mx, numpy as np, json
bad = []
length, channels = 65, 16
for size in (17, 32, 64):
    padding = size // 2
    out_length = length + 2 * padding - size + 1
    x = mx.ones((1, length, channels)); w = mx.ones((channels, size, channels))
    ct = mx.ones((1, out_length, channels))
    _, (dx,) = mx.vjp(lambda a: mx.conv1d(a, w, padding=padding), (x,), (ct,)); mx.eval(dx)
    counts = [min(out_length - 1, i + padding) - max(0, i + padding - size + 1) + 1 for i in range(length)]
    exp = np.broadcast_to((np.array(counts, np.float32) * channels)[None, :, None], (1, length, channels))
    d = np.array(dx)
    if not np.array_equal(d, exp):
        bad.append((size, int(np.sum(d != exp))))
print(json.dumps({"reproduced": bool(bad), "evidence": f"(filter size, wrong elements of dx): {bad}" if bad else "dx exact"}))
""")

check("mlx_conv2d_partial_out_channels", "mlx", "ml-explore/mlx#4653")("""
import mlx.core as mx, numpy as np, json
bad = []
rng = np.random.default_rng(0)
for O in (32, 48):
    xn = rng.standard_normal((1, 1, 9601, 128)).astype(np.float32); wn = rng.standard_normal((O, 1, 7, 128)).astype(np.float32)
    y = mx.conv2d(mx.array(xn), mx.array(wn), stride=(1, 1), padding=(0, 3)); mx.eval(y)
    yc = mx.conv2d(mx.array(xn), mx.array(wn), stride=(1, 1), padding=(0, 3), stream=mx.cpu); mx.eval(yc)
    diff = float(np.max(np.abs(np.array(y) - np.array(yc))))
    if not np.allclose(np.array(y), np.array(yc), atol=1e-2, rtol=1e-3):
        bad.append((O, diff))
print(json.dumps({"reproduced": bool(bad), "evidence": f"GPU vs CPU conv2d mismatch (O, max diff): {bad}" if bad else "GPU result equals CPU result (out-of-bounds weight reads did not change the output)"}))
""")

check("mlx_sort_multiblock_rows", "mlx", "ml-explore/mlx#4807")("""
import mlx.core as mx, numpy as np, json
rng = np.random.default_rng(0)
xn = rng.random((2, 2_100_000), dtype=np.float32)
y = np.array(mx.sort(mx.array(xn), axis=1))
ok = np.array_equal(y, np.sort(xn, axis=1))
bad_rows = [int(r) for r in range(2) if not np.array_equal(y[r], np.sort(xn[r]))]
print(json.dumps({"reproduced": not ok, "evidence": f"mx.sort wrong in rows {bad_rows}; first mismatch index {int(np.argmax(y != np.sort(xn, axis=1)))}" if not ok else "sorted correctly"}))
""")

check("mlx_layer_norm_short_rows", "mlx", "ml-explore/mlx#4772")("""
import mlx.core as mx, numpy as np, json, time
# The out-of-bounds fill loop runs up to 240 extra iterations per thread past the row: the
# visible symptom upstream reported is a large slowdown for short rows (outputs stay correct).
def bench(d, n=2**24):
    x = mx.random.normal((n // d, d)).astype(mx.float16); w = mx.ones((d,), mx.float16); b = mx.zeros((d,), mx.float16)
    mx.eval(x, w, b)
    f = lambda: mx.fast.layer_norm(x, w, b, 1e-5)
    for _ in range(3): mx.eval(f())
    t = time.perf_counter()
    for _ in range(10): mx.eval(f())
    return (time.perf_counter() - t) / 10
t16, t256 = bench(16), bench(256)
xr = mx.random.normal((4, 16)); mx.eval(xr)
y = np.array(mx.fast.layer_norm(xr, mx.ones((16,)), mx.zeros((16,)), 1e-5)); xn = np.array(xr)
ref = (xn - xn.mean(-1, keepdims=True)) / np.sqrt(xn.var(-1, keepdims=True) + 1e-5)
slow = t16 > 3 * t256
print(json.dumps({"reproduced": slow, "evidence": f"same element count: rows of 16 take {t16*1e3:.1f} ms vs rows of 256 {t256*1e3:.1f} ms ({t16/t256:.1f}x); outputs correct: {bool(np.allclose(y, ref, atol=1e-4))}"}))
""")

check("mlx_softmax_many_rows", "mlx", "ml-explore/mlx#4717")("""
import mlx.core as mx, numpy as np, json
x = mx.zeros(((1 << 27) + 64, 4), dtype=mx.float16)
y = mx.softmax(x, axis=-1); mx.eval(y)
a = np.array(y[-1000:]).astype(np.float32)
frac = float(np.mean(np.isclose(a, 0.25)))
print(json.dumps({"reproduced": frac < 1.0, "evidence": f"softmax of zero rows must be 0.25; fraction correct in the last 1000 rows: {frac:.3f}"}))
""")

check("torch_int8pack_mm_large_m", "torch", "pytorch/pytorch#207900")("""
import torch, json
torch.manual_seed(0)
M, K, N = 2048, 2048, 2048
x = torch.randint(-8, 8, (M, K), dtype=torch.float32, device="mps")
w = torch.randint(-128, 128, (N, K), dtype=torch.int8, device="mps")
s = torch.randint(1, 4, (N,), dtype=torch.float32, device="mps")
ref = (x.cpu() @ w.cpu().float().T) * s.cpu()
runs, wrong, worst = 40, 0, 0
for _ in range(runs):
    out = torch._weight_int8pack_mm(x, w, s).cpu()
    bad = int((~torch.isclose(out, ref, rtol=1e-3, atol=1.0)).sum())
    wrong += bad > 0; worst = max(worst, bad)
print(json.dumps({"reproduced": wrong > 0, "evidence": f"{wrong}/{runs} runs gave wrong results (max {worst} wrong elements); inputs are small integers so exact results are expected"}))
""")


def run(name: str, timeout: float = 900) -> dict:
    lib, ref, code = CHECKS[name]
    try:
        p = subprocess.run([sys.executable, "-c", code], capture_output=True, text=True,
                           timeout=timeout)
    except subprocess.TimeoutExpired:
        return dict(name=name, ref=ref, verdict="ERROR", evidence="timeout")
    line = next((ln for ln in reversed(p.stdout.splitlines()) if ln.startswith("{")), None)
    if line is None:
        return dict(name=name, ref=ref, verdict="ERROR", evidence=(p.stderr or p.stdout)[-400:])
    r = json.loads(line)
    return dict(name=name, ref=ref, verdict="REPRODUCED" if r["reproduced"] else "NOT-OBSERVED",
                evidence=r["evidence"])


def main(argv=None):
    import argparse
    ap = argparse.ArgumentParser(prog="airlean dev repro known", description=__doc__,
                                 formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("names", nargs="*", metavar="NAME",
                    help="checks to run (default: all): " + ", ".join(CHECKS))
    names = ap.parse_args(argv).names
    bad = [n for n in names if n not in CHECKS]
    if bad:
        ap.error(f"unknown check {', '.join(bad)}")
    out = []
    for n in names or list(CHECKS):
        r = run(n)
        out.append(r)
        print(f"{r['verdict']:13s} {n:36s} {r['ref']:24s} {r['evidence']}", flush=True)
    return out


if __name__ == "__main__":
    main()
