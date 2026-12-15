"""Common MLX ops on small, partly odd shapes: matmul/addmm/gemv, conv, norms, rope, softmax and
reductions, sort/argsort/topk, gather/scatter, FFT."""
import mlx.core as mx

mx.random.seed(0)
r = mx.random.normal
res = []
for dt in (mx.float32, mx.float16):
    for (m, k, n) in ((1, 7, 13), (33, 65, 17), (130, 257, 3), (64, 128, 96), (5, 129, 300)):
        res.append(r((m, k)).astype(dt) @ r((k, n)).astype(dt))
    res.append(r((3, 5, 9)).astype(dt) @ r((9, 11)).astype(dt))
    res.append(mx.addmm(r((24,)).astype(dt), r((40, 24)).astype(dt), r((24, 24)).astype(dt)))
    res.append(r((129,)).astype(dt) @ r((129, 70)).astype(dt))

x = r((2, 15, 15, 3))
res.append(mx.conv2d(x, r((8, 3, 3, 3)), padding=1))
res.append(mx.conv2d(r((2, 16, 16, 8)), r((8, 3, 3, 2)), stride=2, padding=1, groups=4))
res.append(mx.conv1d(r((3, 50, 6)), r((5, 4, 6)), padding=2))
res.append(mx.conv_transpose2d(r((1, 7, 7, 4)), r((6, 3, 3, 4)), stride=2))

for shape in ((4, 100), (3, 1031), (2, 4096)):
    y = r(shape)
    res += [mx.fast.layer_norm(y, r(shape[-1:]), r(shape[-1:]), 1e-5),
            mx.fast.rms_norm(y, r(shape[-1:]), 1e-6), mx.softmax(y, -1),
            mx.logsumexp(y, -1), y.max(-1), mx.argmax(y, -1), mx.cumsum(y, -1), y.sum(0)]
q = r((1, 4, 10, 32)).astype(mx.float16)
res += [mx.fast.rope(q, 32, traditional=t, base=1e4, scale=1.0, offset=3) for t in (False, True)]

s = r((7, 1000))
res += [mx.sort(s, -1), mx.argsort(s, -1), mx.topk(s, 5, -1), mx.sort(r((3, 4100)), -1),
        mx.argpartition(s, 10, -1)]

t = r((50, 16))
i = mx.random.randint(0, 50, (37,))
res += [t[i], mx.take_along_axis(t, mx.random.randint(0, 50, (5, 16)), 0),
        t.at[i].add(r((37, 16))), mx.zeros((50,)).at[i].add(1.0),
        mx.put_along_axis(t, mx.random.randint(0, 16, (50, 2)), mx.ones((50, 2)), 1)]

f = r((4, 100))
res += [mx.fft.fft(f), mx.fft.rfft(f), mx.fft.irfft(mx.fft.rfft(r((3, 64)))), mx.fft.fft2(r((16, 12)))]
mx.eval(res)
print(sum(float(mx.abs(a).sum().item()) for a in res if a.dtype != mx.complex64))
