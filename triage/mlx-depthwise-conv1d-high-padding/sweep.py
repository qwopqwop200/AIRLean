import numpy as np, mlx.core as mx, itertools
def ref(x, w, lo, hi, groups):
    N, L, C = x.shape; O, K, I = w.shape
    xp = np.pad(x.astype(np.float64), ((0,0),(lo,hi),(0,0)))
    Lo = L + lo + hi - K + 1
    out = np.zeros((N, Lo, O))
    og = O // groups
    for g in range(groups):
        xs = xp[:, :, g*I:(g+1)*I]; ws = w[g*og:(g+1)*og].astype(np.float64)
        for t in range(Lo):
            out[:, t, g*og:(g+1)*og] = np.einsum('nki,oki->no', xs[:, t:t+K], ws)
    return out
rng = np.random.default_rng(0)
print(mx.__version__)
for dt, (N,L,C,O,K,groups), (lo,hi) in itertools.product(
        ["float16", "float32"],
        [(3,127,8,8,31,8), (1,64,8,8,31,8), (1,64,8,8,31,1), (1,64,8,8,1,8), (1,64,32,32,5,32), (1,64,4,8,9,2)],
        [(0,3),(3,0),(3,3),(0,0),(2,5)]):
    x = rng.standard_normal((N,L,C)).astype(dt); w = rng.standard_normal((O,K,C//groups)).astype(dt)
    r = ref(x, w, lo, hi, groups)
    outs = {}
    for dev in ("gpu","cpu"):
        with mx.stream(getattr(mx, dev)):
            outs[dev] = np.array(mx.conv_general(mx.array(x), mx.array(w), padding=([lo],[hi]), groups=groups)).astype(np.float64)
    tol = (1e-2 if dt=="float16" else 1e-4) * (np.abs(x).max()*np.abs(w).max()*K*C/groups + 1)
    bg = (~(np.abs(outs['gpu']-r) <= tol)).sum(); bc = (~(np.abs(outs['cpu']-r) <= tol)).sum()
    if bg or bc:
        print(dt, (N,L,C,O,K,groups), (lo,hi), "gpu bad", bg, "cpu bad", bc, "of", r.size, "nan", np.isnan(outs['gpu']).sum())
print("done")
