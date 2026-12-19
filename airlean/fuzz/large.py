"""Large-size tests (index overflow at 2^27 rows / 2^31 elements).

Inputs are closed-form patterns so the reference is computed cheaply and exactly; outputs are
checked completely (chunked) or at many sampled positions including the tail.  Each test runs
on the GPU (3x) and on the library's CPU backend.  Memory: <= ~6.5 GB peak per test (uint8 /
float16 data), freed between tests.  Tests kept in bug folders (airlean/engine/bugdb.py, fuzz_ops.py)
are merged into MLX_TESTS / TORCH_TESTS at their positions.
"""
from __future__ import annotations

import gc
import time

import numpy as np

TWO31 = 1 << 31


def _mx():
    import mlx.core as mx
    return mx


# ----------------------------------------------------------------------------- MLX tests
# each returns (ok: bool, detail: str); dev in {'gpu', 'cpu'}

def mlx_rows_past_2_27(dev, op="softmax"):
    """softmax/logsumexp/rms_norm/layer_norm over 2^27+5 rows of length 2 (MLX #4717)."""
    mx = _mx()
    R = (1 << 27) + 5
    r = np.arange(R, dtype=np.int32)
    a = ((r % 7) * 0.25).astype(np.float16)
    b = (-(r % 5) * 0.5).astype(np.float16)
    del r
    with mx.stream(mx.gpu if dev == "gpu" else mx.cpu):
        x = mx.stack([mx.array(a), mx.array(b)], axis=1)
        del a, b
        if op == "softmax":
            y = mx.softmax(x, axis=-1, precise=True)
        elif op == "logsumexp":
            y = mx.logsumexp(x, axis=-1)
        elif op == "rms_norm":
            y = mx.fast.rms_norm(x, None, 1e-5)
        else:
            y = mx.fast.layer_norm(x, None, None, 1e-5)
        mx.eval(y)
        y = np.array(y.astype(mx.float32))
    del x
    return _check_rows(y, R, op)


def _row_table(op):
    tab = np.zeros((35, 2))
    for k7 in range(7):
        for k5 in range(5):
            av, bv = np.float64(np.float16(k7 * 0.25)), np.float64(np.float16(-k5 * 0.5))
            v = np.array([av, bv])
            if op == "softmax":
                e = np.exp(v - v.max())
                tab[k7 * 5 + k5] = e / e.sum()
            elif op == "logsumexp":
                tab[k7 * 5 + k5] = np.log(np.exp(av) + np.exp(bv))
            elif op == "rms_norm":
                tab[k7 * 5 + k5] = v / np.sqrt(np.mean(v * v) + 1e-5)
            else:
                m = v.mean()
                tab[k7 * 5 + k5] = (v - m) / np.sqrt(np.mean((v - m) ** 2) + 1e-5)
    return tab


def _check_rows(y, R, op):
    tab = _row_table(op)
    bad = 0
    first = None
    C = 1 << 23
    for s0 in range(0, R, C):
        idx = np.arange(s0, min(R, s0 + C))
        key = (idx % 7) * 5 + (idx % 5)
        e = tab[key] if op != "logsumexp" else tab[key][:, 0]
        g = y[s0:s0 + len(idx)]
        bm = ~(np.abs(g - e) <= 2e-2 * (np.abs(e) + 1e-2))
        if bm.ndim > 1:
            bm = bm.any(axis=1)
        nb = int(bm.sum())
        if nb and first is None:
            first = int(s0 + np.flatnonzero(bm)[0])
        bad += nb
    if bad:
        e = tab[(first % 7) * 5 + first % 5]
        return False, f"{bad} of {R} rows wrong; first bad row {first} (2^27 = {1 << 27}); got {y[first]} expected {e if op != 'logsumexp' else e[0]}"
    return True, f"all {R} rows correct"


def mlx_max_argmax_2_31(dev):
    """max/argmax over 2^31+64 uint8 elements (shape (2, 2^30+32); MLX shape dims are int32) with
    the unique maximum past flat index 2^31."""
    mx = _mx()
    n = (1 << 30) + 32
    pos = TWO31 + 37
    host = np.zeros((2, n), np.uint8)
    host.reshape(-1)[pos] = 200
    host.reshape(-1)[12345] = 100
    with mx.stream(mx.gpu if dev == "gpu" else mx.cpu):
        x = mx.array(host)
        del host
        m, am = mx.max(x), mx.argmax(x)
        mx.eval(m, am)
        m, am = int(m.item()), int(am.item())
    del x
    ok = (m == 200 and am == pos)
    return ok, f"max={m} (exp 200) argmax={am} (exp {pos})"


def mlx_concat_2_31(dev):
    """concatenate two uint8 (2^15+1, 2^15) arrays along axis 0: output 2^31+2^16 elements (MLX #4758)."""
    mx = _mx()
    R, C = (1 << 15) + 1, 1 << 15
    with mx.stream(mx.gpu if dev == "gpu" else mx.cpu):
        a = mx.full((R, C), 1, dtype=mx.uint8)
        b = mx.full((R, C), 2, dtype=mx.uint8)
        c = mx.concatenate([a, b], axis=0)
        mx.eval(c)
        del a, b
        host = np.array(c).reshape(-1)
    del c
    h = R * C
    b1 = int(np.count_nonzero(host[:h] != 1))
    b2 = int(np.count_nonzero(host[h:] != 2))
    first = int(np.flatnonzero(host[h:] != 2)[0]) + h if b2 else None
    del host
    return (b1 == 0 and b2 == 0), f"wrong in first half: {b1}, wrong in second half: {b2} (first bad flat index {first}; 2^31 = {TWO31})"


def mlx_pad_2_31(dev):
    """pad a uint8 array so that the output has > 2^31 elements (MLX #4744)."""
    mx = _mx()
    n = (1 << 30) + 7
    with mx.stream(mx.gpu if dev == "gpu" else mx.cpu):
        x = mx.full((2, n), 3, dtype=mx.uint8)
        y = mx.pad(x, [(0, 0), (5, 9)], constant_values=7)
        mx.eval(y)
        del x
        host = np.array(y)
    del y
    exp_row = np.concatenate([np.full(5, 7, np.uint8), np.full(n, 3, np.uint8), np.full(9, 7, np.uint8)])
    bad = int(np.count_nonzero(host[0] != exp_row)) + int(np.count_nonzero(host[1] != exp_row))
    first = None
    if bad:
        fb = np.flatnonzero((host != exp_row).reshape(-1))[0]
        first = int(fb)
    del host
    return bad == 0, f"{bad} wrong elements of {2 * (n + 14)} (first flat index {first}; 2^31 = {TWO31})"


def mlx_strided_unary_2_31(dev):
    """negative of a transposed int8 view with 2^31+ elements (index arithmetic)."""
    mx = _mx()
    A, B = (1 << 16) + 1, (1 << 15) + 1
    with mx.stream(mx.gpu if dev == "gpu" else mx.cpu):
        i = ((mx.arange(A, dtype=mx.int32) * 3) % 101).astype(mx.uint8).reshape(A, 1)
        j = ((mx.arange(B, dtype=mx.int32) * 5) % 101).astype(mx.uint8).reshape(1, B)
        s = i + j
        x = mx.where(s >= 101, s - 101, s).astype(mx.int8)  # (A, B), avoids 16 GiB int32 broadcast
        del s
        mx.eval(x)
        y = mx.negative(mx.transpose(x))                    # (B, A) strided read
        mx.eval(y)
        del x
        host = np.array(y)
    del y
    bad = 0
    a_idx = np.arange(A, dtype=np.int64)
    for j0 in range(0, B, 512):
        jj = np.arange(j0, min(B, j0 + 512), dtype=np.int64).reshape(-1, 1)
        exp = (-((a_idx.reshape(1, -1) * 3 + jj * 5) % 101)).astype(np.int8)
        bad += int((host[j0:j0 + len(jj)] != exp).sum())
    del host
    return bad == 0, f"{bad} wrong elements of {A * B} (rows of the transposed view)"


def mlx_take_2_31(dev):
    """flat take from a (2, 2^30+500) uint8 source at indices beyond 2^31."""
    mx = _mx()
    n = (1 << 30) + 500
    idx = np.array([0, 5, TWO31 - 1, TWO31, TWO31 + 1, TWO31 + 999, 1 << 30], np.uint32)
    host = np.zeros((2, n), np.uint8)
    flat = host.reshape(-1)
    for k, i in enumerate(idx):
        flat[int(i)] = 10 + k
    with mx.stream(mx.gpu if dev == "gpu" else mx.cpu):
        x = mx.array(host)
        del host, flat
        y = np.array(mx.take(x, mx.array(idx)))
    del x
    exp = np.arange(10, 10 + len(idx), dtype=np.uint8)
    return bool(np.array_equal(y, exp)), f"got {y.tolist()} exp {exp.tolist()}"


MLX_TESTS = {
    "softmax_rows_2^27": lambda dev: mlx_rows_past_2_27(dev, "softmax"),
    "logsumexp_rows_2^27": lambda dev: mlx_rows_past_2_27(dev, "logsumexp"),
    "rms_norm_rows_2^27": lambda dev: mlx_rows_past_2_27(dev, "rms_norm"),
    "layer_norm_rows_2^27": lambda dev: mlx_rows_past_2_27(dev, "layer_norm"),
    "max_argmax_2^31": mlx_max_argmax_2_31,
    "concat_2^31": mlx_concat_2_31,
    "pad_2^31": mlx_pad_2_31,
    "strided_negative_2^31": mlx_strided_unary_2_31,
    "take_2^31": mlx_take_2_31,
}


# ----------------------------------------------------------------------------- torch tests

def torch_strided_unary_2_31(dev):
    import torch
    A, B = (1 << 16) + 1, (1 << 15) + 1
    d = "mps" if dev == "gpu" else "cpu"
    i = ((torch.arange(A, dtype=torch.int32, device=d) * 3) % 101).to(torch.uint8).reshape(A, 1)
    j = ((torch.arange(B, dtype=torch.int32, device=d) * 5) % 101).to(torch.uint8).reshape(1, B)
    s = i + j
    x = torch.where(s >= 101, s - 101, s).to(torch.int8)    # avoids 16 GiB int32 broadcast
    del s
    y = torch.neg(x.t())
    lastrow = y[-1, :].cpu().numpy().astype(np.int64)
    lastcol = y[:, -1].cpu().numpy().astype(np.int64)
    del x, y
    exp_lastrow = -((np.arange(A) * 3 + (B - 1) * 5) % 101).astype(np.int64)
    exp_lastcol = -(((A - 1) * 3 + np.arange(B) * 5) % 101).astype(np.int64)
    ok = bool(np.array_equal(lastrow, exp_lastrow) and np.array_equal(lastcol, exp_lastcol))
    nb = int((lastrow != exp_lastrow).sum() + (lastcol != exp_lastcol).sum())
    return ok, f"lastrow_ok={np.array_equal(lastrow, exp_lastrow)} lastcol_ok={np.array_equal(lastcol, exp_lastcol)} bad={nb}"


def torch_index_select_2_31(dev):
    import torch
    d = "mps" if dev == "gpu" else "cpu"
    n = TWO31 + 1000
    # Tile a 251-byte pattern in 64 MiB chunks to avoid a 32 GiB int64 temporary allocation.
    pat = np.arange(251, dtype=np.uint8)
    buf = np.empty(n, dtype=np.uint8)
    chunk = 64 << 20
    for off in range(0, n, chunk):
        end = min(n, off + chunk)
        m = end - off
        start = off % 251
        reps = (start + m + 250) // 251
        buf[off:end] = np.tile(pat, reps)[start:start + m]
    x = torch.from_numpy(buf).to(d)
    del buf
    idx = torch.tensor([0, 5, TWO31 - 1, TWO31, TWO31 + 1, TWO31 + 999, 1 << 30], dtype=torch.int64, device=d)
    y = torch.index_select(x, 0, idx).cpu().numpy()
    del x
    exp = (idx.cpu().numpy() % 251).astype(np.uint8)
    return bool(np.array_equal(y, exp)), f"got {y.tolist()} exp {exp.tolist()}"


def torch_sum_2_31(dev):
    import torch
    d = "mps" if dev == "gpu" else "cpu"
    n = TWO31 + 64
    x = torch.zeros(n, dtype=torch.uint8, device=d)
    x[TWO31 + 37] = 7
    x[12345] = 1
    s = int(x.sum().item())
    m = int(x.max().item())
    am = int(x.argmax().item())
    del x
    return (s == 8 and m == 7 and am == TWO31 + 37), f"sum={s} (exp 8) max={m} argmax={am} (exp {TWO31 + 37})"


def torch_softmax_rows(dev):
    import torch
    d = "mps" if dev == "gpu" else "cpu"
    R = (1 << 27) + 5
    r = torch.arange(R, dtype=torch.int32, device=d)
    x = torch.stack([((r % 7) * 0.25).to(torch.float16), (-(r % 5) * 0.5).to(torch.float16)], dim=1)
    del r
    y = torch.softmax(x, dim=-1).float().cpu().numpy()
    del x
    return _check_rows(y, R, "softmax")


TORCH_TESTS = {
    "strided_neg_2^31": torch_strided_unary_2_31,
    "index_select_2^31": torch_index_select_2_31,
    "sum_max_argmax_2^31": torch_sum_2_31,
    "softmax_rows_2^27": torch_softmax_rows,
}


def _with_bugdb(tests: dict, registry: str) -> dict:
    """`tests` with the bug folders' tests of `registry` (fuzz_ops.py OPS[registry]: (position,
    name, function); airlean/engine/bugdb.py) put in at their positions."""
    from airlean.engine import bugdb

    from .triage import with_positions
    extra = [(pos, (name, fn)) for _, mod in bugdb.modules("fuzz_ops")
             for pos, name, fn in getattr(mod, "OPS", {}).get(registry, ())]
    return dict(with_positions(tests.items(), extra))


MLX_TESTS = _with_bugdb(MLX_TESTS, "large.MLX_TESTS")
TORCH_TESTS = _with_bugdb(TORCH_TESTS, "large.TORCH_TESTS")


def run_test(lib, name, dev):
    t0 = time.time()
    fn = (MLX_TESTS if lib == "mlx" else TORCH_TESTS)[name]
    try:
        ok, detail = fn(dev)
    except Exception as e:
        ok, detail = None, f"error: {type(e).__name__}: {str(e)[:300]}"
    gc.collect()
    try:
        if lib == "mlx":
            _mx().clear_cache()
        else:
            import torch
            torch.mps.empty_cache()
    except Exception:
        pass
    return ok, detail, round(time.time() - t0, 1)
