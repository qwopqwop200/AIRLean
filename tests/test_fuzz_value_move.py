"""Unit tests for Lean fuzzcheck exact deciders on value-movement, indexing, shape, cmp, uint,
in-place, search, and order ops (#51, C3)."""
from __future__ import annotations

import numpy as np
import pytest

from airlean.fuzz import dtypes as D
from airlean.fuzz import gen as G
from airlean.fuzz import leanfuzz, ops
from airlean.fuzz.core import logical_inputs
from airlean.fuzz.leanfuzz_move import MOVE_EXTRACT
from airlean.fuzz.tolerance import Mismatch


def test_lean_reference_op_count_increased():
    reg = ops.registry()
    supported = set(leanfuzz.EXTRACT) | set(leanfuzz.ELEM)
    have = [s for s in reg.values() if s.name in supported]
    # Baseline before #51 was 139 (lib, op) specs; #51 adds 126 value-movement specs -> 265.
    assert len(have) >= 260


@pytest.mark.parametrize(
    "lib,name",
    [
        # gather / take / index_dt
        ("mlx", "take"),
        ("mlx", "take_along_axis"),
        ("mlx", "take_flat"),
        ("mlx", "put_along_axis"),
        ("mlx", "at_add"),
        ("mlx", "m_gather"),
        ("mlx", "m_take"),
        ("mlx", "m_take_along"),
        ("mlx", "m_put_along"),
        ("mlx", "m_scatter_op"),
        ("torch", "gather"),
        ("torch", "index_select"),
        ("torch", "scatter"),
        ("torch", "scatter_add"),
        ("torch", "index_add"),
        # inplace
        ("torch", "copy_"),
        ("torch", "index_copy_"),
        ("torch", "index_fill_"),
        ("torch", "index_add_"),
        ("torch", "index_reduce_"),
        ("torch", "masked_fill_"),
        # shape / select / pad
        ("mlx", "tril"),
        ("mlx", "triu"),
        ("mlx", "clip"),
        ("mlx", "nan_to_num"),
        ("mlx", "pad"),
        ("mlx", "roll"),
        ("mlx", "tile"),
        ("mlx", "repeat"),
        ("mlx", "as_strided"),
        ("mlx", "where_bcast"),
        ("mlx", "m_where"),
        ("torch", "flip"),
        ("torch", "roll"),
        ("torch", "pad"),
        ("torch", "where"),
        ("torch", "masked_fill"),
        ("torch", "masked_select"),
        ("torch", "masked_scatter"),
        ("torch", "channel_shuffle"),
        ("torch", "pixel_shuffle"),
        ("torch", "pixel_unshuffle"),
        ("torch", "unfold"),
        ("torch", "unfold2d"),
        ("torch", "diag_embed"),
        ("torch", "diagonal"),
        ("torch", "repeat_interleave"),
        ("torch", "nonzero"),
        ("torch", "argwhere"),
        ("torch", "triu_indices"),
        ("torch", "index_put"),
        ("torch", "index_put_acc"),
        ("torch", "put"),
        ("torch", "take"),
        ("torch", "clamp_t"),
        ("torch", "bitwise_or"),
        ("torch", "bitwise_not"),
        ("torch", "lshift"),
        ("torch", "rshift"),
        ("torch", "count_nonzero"),
        # cmp / logic / cat
        ("mlx", "m_equal"),
        ("mlx", "m_less"),
        ("mlx", "m_logical_and"),
        ("mlx", "m_logical_not"),
        ("mlx", "m_divmod"),
        ("torch", "t_eq"),
        ("torch", "t_lt"),
        ("torch", "t_logical_xor"),
        ("torch", "t_gcd"),
        ("torch", "t_lcm"),
        ("torch", "cat"),
        # uint
        ("torch", "u_add"),
        ("torch", "u_sub"),
        ("torch", "u_mul"),
        ("torch", "u_maximum"),
        ("torch", "u_minimum"),
        ("torch", "u_bitwise_and"),
        ("torch", "u_bitwise_or"),
        ("torch", "u_bitwise_xor"),
        ("torch", "u_cast"),
        ("torch", "u_any"),
        ("torch", "u_all"),
        ("torch", "u_prod"),
        ("torch", "u_cumprod"),
        ("torch", "u_count_nonzero"),
        ("torch", "u_eq"),
        ("torch", "u_ne"),
        ("torch", "u_gather"),
        ("torch", "u_scatter"),
        ("torch", "u_scatter_add"),
        ("torch", "u_index_add"),
        # search / unique
        ("mlx", "searchsorted"),
        ("torch", "searchsorted"),
        ("torch", "searchsorted_batched"),
        ("torch", "bucketize"),
        ("torch", "unique"),
        # order / sort / stats
        ("torch", "kthvalue"),
        ("torch", "median"),
        ("torch", "median_dim"),
        ("torch", "nanmedian_dim"),
        ("torch", "mode"),
        ("torch", "topk"),
        ("torch", "topk_dt"),
        ("mlx", "topk"),
        ("mlx", "argpartition"),
        ("mlx", "median"),
        ("mlx", "minmax"),
        ("mlx", "count_nonzero"),
    ],
)
def test_value_move_op_within_and_confirmed(lib, name):
    """Every representative op must return `within` on exact output and `confirmed` on a wrong output."""
    if lib == "torch":
        pytest.importorskip("torch")
    s = ops.get(lib, name)
    assert name in MOVE_EXTRACT
    verified = False
    for seed in range(25):
        c = s.gen(G.Ctx(np.random.default_rng(seed), lib))
        x = logical_inputs(c)
        try:
            refs = s.ref(x, c.params, c)
        except Exception:
            continue
        if not refs:
            continue
        r0 = np.asarray(refs[0])
        if name == "argpartition":
            r0 = np.argpartition(x["x"], c.params["k"] - 1, axis=c.params["axis"]).astype(np.int64)
        if r0.size == 0 or np.iscomplexobj(r0):
            continue
        if r0.dtype == object:
            r0 = D.int_wrap(r0, c.dtype)
        w = (0,) * r0.ndim
        m = Mismatch("val", where=list(w), out=0)
        ok, why, ans = leanfuzz.decide(s, c, [r0], [r0], m, cpu=[r0])
        if not ans or ans[0]["verdict"] == "unchecked":
            continue
        assert not ok and ans[0]["verdict"] == "within", f"FP on {lib}.{name} seed={seed}: {why}"
        bad = r0.copy()
        if name == "argpartition":
            bad[w] = x["x"].shape[c.params["axis"]] + 5
        elif bad.dtype == np.bool_:
            bad[w] = not bool(bad[w])
        elif bad.dtype.kind in "iu":
            info = np.iinfo(bad.dtype)
            v = int(bad[w])
            bad[w] = v + 1 if v < info.max else v - 1
        else:
            v = float(bad[w])
            bad[w] = 12345.0 if np.isnan(v) or np.isinf(v) or abs(v) < 100 else -v - 100.0
        ok2, why2, _ = leanfuzz.decide(s, c, [bad], [r0], m, cpu=[r0])
        assert ok2, f"Expected confirmed on corrupted {lib}.{name} seed={seed}: {why2}"
        verified = True
        break
    assert verified, f"No checkable seed found for {lib}.{name}"


def test_ftz_subnormal_safety_in_cmp_and_move():
    """Subnormal flushing on float32/bfloat16 must never trigger a false positive."""
    sub = float(np.float32(1e-40))  # float32 subnormal -> flushes to 0 on Apple GPU
    hx_sub = leanfuzz.hx(sub)
    hx_zero = leanfuzz.hx(0.0)
    # m_equal(sub, 0.0): IEEE says 0, GPU FTZ says 1 -> BOTH must be `within`!
    ans = leanfuzz.run([
        f"id=0 op=mlx.m_equal dt=float32 odt=bool gpu=1 ref=0 x={hx_sub} y={hx_zero} cmp=eq",
        f"id=1 op=mlx.m_equal dt=float32 odt=bool gpu=0 ref=0 x={hx_sub} y={hx_zero} cmp=eq",
        # kMove of a float32 subnormal: flushed 0.0 must be `within`, 1.0 must be `confirmed`
        f"id=2 op=torch.flip dt=float32 odt=float32 gpu={hx_zero} ref={hx_sub} x={hx_sub}",
        f"id=3 op=torch.flip dt=float32 odt=float32 gpu={leanfuzz.hx(1.0)} ref={hx_sub} x={hx_sub}",
    ])
    assert [a["verdict"] for a in ans] == ["within", "within", "within", "confirmed"]
