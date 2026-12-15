"""Exclusive scans on non-contiguous inputs (MLX in-place scan path). Recorded by head_replay.py."""
import numpy as np
import mlx.core as mx

CASES = [  # (op, dtype, shape before the [:, ::2] view, axis, reverse)
    ("cumsum", "int32", (2, 20000), 1, False),   # contig_scan, axis of 10000 (> one 4096-element block)
    ("cumsum", "int32", (2, 20000), 1, True),
    ("cumsum", "int32", (300, 64), 0, False),    # strided_scan, 300 rows (> one 32-row block)
    ("cumsum", "int32", (300, 64), 0, True),
    ("cummax", "int64", (300, 64), 0, False),
    ("cumprod", "int64", (300, 64), 0, True),
]


def make(dtype, shape, seed, op="cumsum"):
    rng = np.random.default_rng(seed)
    if op == "cummax":   # increasing along axis 0, so every prefix maximum is a different value
        return np.cumsum(rng.integers(0, 4, size=shape), axis=0).astype(dtype)
    if op == "cumprod":  # no zeros, so products stay informative (int64 wraps like numpy)
        return rng.choice([-1, 1, 2, 3], size=shape).astype(dtype)
    return rng.integers(-3, 4, size=shape).astype(dtype)


if __name__ == "__main__":
    for i, (op, dt, shape, axis, rev) in enumerate(CASES):
        a = mx.array(make(dt, shape, i, op))
        x = a[:, ::2]
        r = getattr(mx, op)(x, axis=axis, reverse=rev, inclusive=False)
        mx.eval(r)
