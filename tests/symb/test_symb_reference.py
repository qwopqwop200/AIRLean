"""Stage C in Lean (`leaneval --symb`, lean/AIRLean/Symb/) against the Python engine it replaced
(tests/symb_ref/): on the same launches both give the same verdict, the same candidates, the same
DEFINITE (kind, line) with the same witness, and the same SUSPECT (kind, line). docs/analyses.md#symbolic-execution-stage-c-airleansymb.
"""
from __future__ import annotations

import numpy as np
import pytest
import test_symb as ts
from air_ref import air_file
from symb_ref import check as ref
from test_symb import RESAMPLE_SYM, bb, disp, module, resample, resample_pre, u32

from airlean.dispatch import DEFINITE
from airlean.symb import check_all_threads, check_symbolic_sizes

N = ts.N


def summary(r):
    """What both engines must agree on."""
    return (r.verdict,
            r.stats.get("candidates"),
            sorted((f.kind, f.line, f.tier, str(f.details.get("witness_tg")),
                    str(f.details.get("witness_lid")), str(sorted((f.details.get("symbolic_values") or {}).items())))
                   for f in r.findings if f.tier == DEFINITE),
            sorted((f.kind, f.line) for f in r.findings if f.tier != DEFINITE),
            sorted(r.stats.get("incomplete_reasons") or {}))


ALL_THREADS = [
    ("mid_tg_oob_bug", lambda: disp("mid_tg_oob_bug", (200,), (64,),
                                    [bb(0, np.zeros(N, np.float32))], [u32(1, N)])),
    ("mid_tg_oob_ok", lambda: disp("mid_tg_oob_ok", (200,), (64,),
                                   [bb(0, np.zeros(N, np.float32))], [u32(1, N)])),
    ("noguard", lambda: disp("noguard", (4,), (256,), [bb(0, np.ones(1000, np.float32)),
                                                       bb(1, np.zeros(1000, np.float32))])),
    ("mid_tg_div_bug", lambda: disp("mid_tg_div_bug", (200,), (64,),
                                    [bb(0, np.zeros(N, np.uint32))], [u32(1, N)])),
    ("strided_sum_bug", lambda: disp("strided_sum_bug", (100,), (64,),
                                     [bb(0, np.ones(1000, np.float32)),
                                      bb(1, np.zeros(6400, np.float32))], [u32(2, 1000)])),
    ("local_array_bug", lambda: disp("local_array_bug", (100,), (64,),
                                     [bb(0, np.zeros(6400, np.float32))])),
    ("tg_mem_bug", lambda: disp("tg_mem_bug", (100,), (64,),
                                [bb(0, np.zeros(6400, np.float32))], tgm={"0": 256})),
    ("prefix_ok", lambda: disp("prefix_ok", (100,), (64,), [bb(0, np.ones(64, np.float32)),
                                                           bb(1, np.zeros(6400, np.float32))])),
]


@pytest.mark.toolchain
@pytest.mark.parametrize("k,launch", ALL_THREADS, ids=[k for k, _ in ALL_THREADS])
def test_all_threads_agrees_with_the_reference(k, launch):
    m, d = module(k), launch()
    lean = check_all_threads(air_file(m), d, use_cache=False)
    py = ref.check_all_threads(m, d, use_cache=False)
    assert summary(lean) == summary(py)


@pytest.mark.toolchain
def test_handwritten_air_agrees_with_the_reference():
    m, d = ts.ir_launch(ts.OOB_STORE)
    assert summary(check_all_threads(air_file(m), d, use_cache=False)) == \
        summary(ref.check_all_threads(m, d, use_cache=False))


@pytest.mark.toolchain
@pytest.mark.parametrize("k", ["resample_u32", "resample_i32", "resample_u64"])
def test_size_mode_agrees_with_the_reference(k):
    m, d = module(k, "symb_overflow.metal"), resample(k, 1000, 1000)
    lean = check_symbolic_sizes(air_file(m), d, RESAMPLE_SYM, resample_pre)
    py = ref.check_symbolic_sizes(m, d, RESAMPLE_SYM, resample_pre)
    assert summary(lean) == summary(py)


@pytest.mark.toolchain
@pytest.mark.parametrize("case", ["mlx4772_layer_norm",
                                  pytest.param("mlx4740_fft", marks=pytest.mark.slow)])
def test_mlx_known_bugs_agree_with_the_reference(tmp_path, case):
    d, bug, fix = ts.regress_case(tmp_path, case)
    for m in (bug, fix):
        ls = summary(check_all_threads(air_file(m), d, use_cache=False))
        ps = summary(ref.check_all_threads(m, d, use_cache=False))
        assert ls[:4] == ps[:4]
        assert set(ls[4]) - {"loop unroll bound reached"} == set(ps[4])
