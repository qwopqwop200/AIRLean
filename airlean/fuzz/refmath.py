"""float64 reference special functions (no scipy dependency: the venv's numpy 2.x is
incompatible with the base scipy build)."""
from __future__ import annotations

import math

import numpy as np

_erf = np.vectorize(math.erf, otypes=[float])
_erfc = np.vectorize(math.erfc, otypes=[float])


def erf(x):
    x = np.asarray(x, dtype=np.float64)
    return _erf(x) if x.size else x.copy()


def erfc(x):
    x = np.asarray(x, dtype=np.float64)
    return _erfc(x) if x.size else x.copy()


def _erfinv1(y: float) -> float:
    if math.isnan(y) or y < -1 or y > 1:
        return math.nan
    if y == 1:
        return math.inf
    if y == -1:
        return -math.inf
    if y == 0:
        return y
    s = 1.0 if y > 0 else -1.0
    a = abs(y)
    # initial guess (Giles' single-precision approximation), then Newton on erfc for accuracy
    w = -math.log((1.0 - a) * (1.0 + a))
    if w < 5:
        w -= 2.5
        p = 2.81022636e-08
        for c in (3.43273939e-07, -3.5233877e-06, -4.39150654e-06, 0.00021858087, -0.00125372503,
                  -0.00417768164, 0.246640727, 1.50140941):
            p = c + p * w
    else:
        w = math.sqrt(w) - 3
        p = -0.000200214257
        for c in (0.000100950558, 0.00134934322, -0.00367342844, 0.00573950773, -0.0076224613,
                  0.00943887047, 1.00167406, 2.83297682):
            p = c + p * w
    x = p * a
    one_minus = 1.0 - a          # exact for a in [0.5, 1] (Sterbenz)
    for _ in range(6):
        if a > 0.5:
            f = math.erfc(x) - one_minus
            df = -2 / math.sqrt(math.pi) * math.exp(-x * x)
        else:
            f = math.erf(x) - a
            df = 2 / math.sqrt(math.pi) * math.exp(-x * x)
        if df == 0:
            break
        dx = f / df
        x -= dx
        if abs(dx) <= 1e-17 * abs(x):
            break
    return s * x


_erfinv = np.vectorize(_erfinv1, otypes=[float])


def erfinv(y):
    y = np.asarray(y, dtype=np.float64)
    return _erfinv(y) if y.size else y.copy()


def expit(x):
    x = np.asarray(x, dtype=np.float64)
    with np.errstate(over="ignore"):
        e = np.exp(-np.abs(x))
        return np.where(x >= 0, 1 / (1 + e), e / (1 + e))


def logsumexp(a, axis=None, keepdims=False):
    a = np.asarray(a, dtype=np.float64)
    with np.errstate(all="ignore"):
        m = np.max(a, axis=axis, keepdims=True)
        m = np.where(np.isfinite(m), m, 0.0)
        s = np.sum(np.exp(a - m), axis=axis, keepdims=True)
        r = np.log(s) + m
        # +inf present -> +inf; NaN present -> NaN (handled by exp/sum)
        hasinf = np.any(a == np.inf, axis=axis, keepdims=True)
        r = np.where(hasinf & ~np.any(np.isnan(a), axis=axis, keepdims=True), np.inf, r)
    if not keepdims:
        r = np.squeeze(r, axis=axis) if axis is not None else r.reshape(())
    return r
