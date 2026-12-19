"""Regression tests for documented NaN/Inf conventions in fuzzcheck (#52, C4) and graduation of
--oracle special out of preview."""
from __future__ import annotations

import math

import numpy as np

from airlean import verdict
from airlean.fuzz import leanfuzz


def _hx(v: float) -> str:
    return leanfuzz.hx(v)


def _hxs(vs) -> str:
    return leanfuzz.hxs(np.asarray(vs, np.float64))


def test_special_values_graduated_out_of_preview():
    tabs = verdict.decide("verdict tables", {"op": "tables"})
    assert "special-values" not in tabs["preview"]


def test_elementwise_inf_documented_conventions():
    nan, pinf, ninf, zero, one, m1 = math.nan, math.inf, -math.inf, 0.0, 1.0, -1.0
    sub = float(np.float32(1e-40))  # float32 subnormal -> flushes to 0 on Apple GPU
    ans = leanfuzz.run([
        # +inf + (-inf) = NaN
        f"id=0 op=mlx.add dt=float32 odt=float32 gpu={_hx(nan)} ref={_hx(nan)} x={_hx(pinf)} y={_hx(ninf)}",
        f"id=1 op=mlx.add dt=float32 odt=float32 gpu={_hx(zero)} ref={_hx(nan)} x={_hx(pinf)} y={_hx(ninf)}",
        # exp(-inf) = 0, expm1(-inf) = -1, sqrt(-inf) = NaN, rsqrt(+inf) = 0
        f"id=2 op=torch.exp dt=float32 odt=float32 gpu={_hx(zero)} ref={_hx(zero)} x={_hx(ninf)}",
        f"id=3 op=torch.exp dt=float32 odt=float32 gpu={_hx(one)} ref={_hx(zero)} x={_hx(ninf)}",
        f"id=4 op=mlx.expm1 dt=float32 odt=float32 gpu={_hx(m1)} ref={_hx(m1)} x={_hx(ninf)}",
        f"id=5 op=mlx.expm1 dt=float32 odt=float32 gpu={_hx(zero)} ref={_hx(m1)} x={_hx(ninf)}",
        f"id=6 op=torch.sqrt dt=float32 odt=float32 gpu={_hx(zero)} ref={_hx(nan)} x={_hx(ninf)}",
        f"id=7 op=torch.rsqrt dt=float32 odt=float32 gpu={_hx(zero)} ref={_hx(zero)} x={_hx(pinf)}",
        # logaddexp(+inf, 1.0) = +inf; logaddexp(-inf, 2.0) = 2.0
        f"id=8 op=mlx.logaddexp dt=float32 odt=float32 gpu={_hx(pinf)} ref={_hx(pinf)} x={_hx(pinf)} y={_hx(one)}",
        f"id=9 op=mlx.logaddexp dt=float32 odt=float32 gpu={_hx(2.0)} ref={_hx(2.0)} x={_hx(ninf)} y={_hx(2.0)}",
        f"id=10 op=mlx.logaddexp dt=float32 odt=float32 gpu={_hx(nan)} ref={_hx(2.0)} x={_hx(ninf)} y={_hx(2.0)}",
        # subnormal * +inf on flushing format: IEEE gives +inf, FTZ gives NaN -> MUST be unchecked!
        f"id=11 op=mlx.multiply dt=float32 odt=float32 gpu={_hx(nan)} ref={_hx(pinf)} x={_hx(sub)} y={_hx(pinf)}",
        # 0.0 * +inf = NaN (exact zero, not subnormal)
        f"id=12 op=torch.multiply dt=float32 odt=float32 gpu={_hx(zero)} ref={_hx(nan)} x={_hx(zero)} y={_hx(pinf)}",
    ])
    assert [a["verdict"] for a in ans] == [
        "within", "confirmed",
        "within", "confirmed",
        "within", "confirmed",
        "confirmed", "within",
        "within", "within", "confirmed",
        "unchecked",
        "confirmed",
    ]


def test_cross_library_nan_conventions_never_false_positive():
    """Library-specific NaN conventions must not cause false positives across PyTorch vs MLX."""
    nan, one, two = math.nan, 1.0, 2.0
    ans = leanfuzz.run([
        # torch.maximum / torch.max document NaN propagation -> non-NaN GPU output is confirmed
        f"id=0 op=torch.maximum dt=float32 odt=float32 gpu={_hx(two)} ref={_hx(nan)} x={_hx(nan)} y={_hx(two)}",
        f"id=1 op=torch.max dt=float32 odt=float32 gpu={_hx(two)} ref={_hx(nan)} x={_hxs([one, nan, two])}",
        f"id=2 op=torch.max dt=float32 odt=float32 gpu={_hx(nan)} ref={_hx(nan)} x={_hxs([one, nan, two])}",
        # mlx.maximum / mlx.max do NOT document NaN propagation -> MUST stay unchecked (no FP!)
        f"id=3 op=mlx.maximum dt=float32 odt=float32 gpu={_hx(two)} ref={_hx(nan)} x={_hx(nan)} y={_hx(two)}",
        f"id=4 op=mlx.max dt=float32 odt=float32 gpu={_hx(two)} ref={_hx(nan)} x={_hxs([one, nan, two])}",
        f"id=5 op=mlx.min dt=float32 odt=float32 gpu={_hx(one)} ref={_hx(nan)} x={_hxs([one, nan, two])}",
        f"id=6 op=mlx.cummax dt=float32 odt=float32 gpu={_hx(two)} ref={_hx(nan)} x={_hxs([one, nan, two])}",
        # argmax / max_pool on NaN: undocumented across backends -> MUST stay unchecked!
        f"id=7 op=torch.argmax dt=float32 odt=int64 gpu=0 ref=1 x={_hxs([one, nan, two])}",
        f"id=8 op=mlx.argmax dt=float32 odt=int32 gpu=0 ref=1 x={_hxs([one, nan, two])}",
        f"id=9 op=torch.max_pool1d dt=float32 odt=float32 gpu={_hx(two)} ref={_hx(nan)} x={_hxs([one, nan, two])}",
        # sort NaN placement: MLX documents NaN at end; PyTorch allows NaN at start or end
        f"id=10 op=mlx.sort dt=float32 odt=float32 gpu={_hx(nan)} ref={_hx(one)} x={_hxs([two, nan, one])} j=0 desc=0 stable=0 what=value",
        f"id=11 op=torch.sort dt=float32 odt=float32 gpu={_hx(nan)} ref={_hx(one)} x={_hxs([two, nan, one])} j=0 desc=0 stable=0 what=value",
        f"id=12 op=torch.sort dt=float32 odt=float32 gpu={_hx(one)} ref={_hx(one)} x={_hxs([two, nan, one])} j=0 desc=0 stable=0 what=value",
    ])
    assert [a["verdict"] for a in ans] == [
        "confirmed", "confirmed", "within",
        "unchecked", "unchecked", "unchecked", "unchecked",
        "unchecked", "unchecked", "unchecked",
        "confirmed", "within", "within",
    ]


def test_sum_lse_softmax_dot_norm_specials():
    nan, pinf, ninf, zero, one = math.nan, math.inf, -math.inf, 0.0, 1.0
    huge = float(np.float16(60000.0))
    ans = leanfuzz.run([
        # sum: NaN -> NaN; +inf + -inf -> NaN; single +inf with safe finite terms -> +inf
        f"id=0 op=mlx.sum dt=float32 odt=float32 gpu={_hx(one)} ref={_hx(nan)} x={_hxs([one, nan, 2.0])}",
        f"id=1 op=torch.sum dt=float32 odt=float32 gpu={_hx(pinf)} ref={_hx(nan)} x={_hxs([pinf, one, ninf])}",
        f"id=2 op=mlx.sum dt=float32 odt=float32 gpu={_hx(zero)} ref={_hx(pinf)} x={_hxs([one, pinf, 2.0])}",
        f"id=3 op=mlx.sum dt=float32 odt=float32 gpu={_hx(pinf)} ref={_hx(pinf)} x={_hxs([one, pinf, 2.0])}",
        # sum with +inf AND huge negative finite terms that could overflow float16 -> unchecked!
        f"id=4 op=mlx.sum dt=float16 odt=float16 gpu={_hx(nan)} ref={_hx(pinf)} x={_hxs([-huge, -huge, pinf])}",
        # logsumexp: +inf -> +inf, all -inf -> -inf, NaN -> NaN
        f"id=5 op=mlx.logsumexp dt=float32 odt=float32 gpu={_hx(zero)} ref={_hx(pinf)} x={_hxs([one, pinf])}",
        f"id=6 op=torch.logsumexp dt=float32 odt=float32 gpu={_hx(zero)} ref={_hx(ninf)} x={_hxs([ninf, ninf])}",
        f"id=7 op=torch.logsumexp dt=float32 odt=float32 gpu={_hx(zero)} ref={_hx(nan)} x={_hxs([one, nan])}",
        # softmax: -inf element with finite max -> 0 (softmax) / -inf (log_softmax)
        f"id=8 op=torch.softmax dt=float32 odt=float32 gpu={_hx(zero)} ref={_hx(zero)} x={_hxs([ninf, one])} j=0",
        f"id=9 op=torch.softmax dt=float32 odt=float32 gpu={_hx(one)} ref={_hx(zero)} x={_hxs([ninf, one])} j=0",
        f"id=10 op=mlx.log_softmax dt=float32 odt=float32 gpu={_hx(zero)} ref={_hx(ninf)} x={_hxs([ninf, one])} j=0",
        # softmax with +inf or all -inf: conventions vary -> MUST be unchecked!
        f"id=11 op=torch.softmax dt=float32 odt=float32 gpu={_hx(zero)} ref={_hx(nan)} x={_hxs([pinf, one])} j=0",
        f"id=12 op=mlx.softmax dt=float32 odt=float32 gpu={_hx(zero)} ref={_hx(nan)} x={_hxs([ninf, ninf])} j=0",
        # matmul & rms_norm with NaN -> NaN; with +inf -> unchecked
        f"id=13 op=mlx.matmul dt=float32 odt=float32 gpu={_hx(zero)} ref={_hx(nan)} a={_hxs([one, nan])} b={_hxs([one, one])}",
        f"id=14 op=mlx.matmul dt=float32 odt=float32 gpu={_hx(zero)} ref={_hx(pinf)} a={_hxs([one, pinf])} b={_hxs([one, one])}",
        f"id=15 op=mlx.rms_norm dt=float32 odt=float32 gpu={_hx(zero)} ref={_hx(nan)} x={_hxs([one, nan])} j=0 eps={_hx(1e-5)}",
    ])
    assert [a["verdict"] for a in ans] == [
        "confirmed", "confirmed", "confirmed", "within",
        "unchecked",
        "confirmed", "confirmed", "confirmed",
        "within", "confirmed", "confirmed",
        "unchecked", "unchecked",
        "confirmed", "unchecked", "confirmed",
    ]
