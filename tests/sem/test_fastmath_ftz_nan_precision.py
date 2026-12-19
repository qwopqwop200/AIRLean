"""Fast-math (fdiv fast, air.convert, air.divide, air.rsqrt, transcendentals) and FTZ
attribution in Nan/Birth, BirthRun, ShadowRun, and Precision."""
from __future__ import annotations

import math

import numpy as np
import pytest
from air_ref import air_file
from air_ref.parse import parse_module
from test_precision import HDR, LOAD, MD, STORE
from test_sem_ir import DL

from airlean.checks import nan, precision
from airlean.dispatch import SUSPECT, BufferBinding, Dispatch
from airlean.lean import nan as nanlean

pytestmark = pytest.mark.lean
INF, NAN = math.inf, math.nan


def _birth_cause(inst: str, callee: str, kind: str, operands: list, result: float, *,
                 fast: bool = False, ftz: bool = True):
    (ans,) = nanlean.ask([{
        "op": "birth", "inst": inst, "callee": callee, "kind": kind,
        "fast": fast, "ftz": ftz,
        "operands": [[nanlean.bits(x) if isinstance(x, float) else None] for x in operands],
        "result": [nanlean.bits(result)],
    }])
    return ans["cause"]


def _dispatch(body: str, decls: str, inp):
    x = np.array(inp, np.float32)
    n = len(x)
    path = air_file(parse_module(DL + decls + "\n" + HDR + body + "\n}\n" + MD, "i11.ll"))
    d = Dispatch(
        kernel="k", dispatch_kind="threads", grid=(n, 1, 1), threads_per_threadgroup=(n, 1, 1),
        buffers=[
            BufferBinding(0, 4 * n, data=bytes(4 * n), data_valid=True),
            BufferBinding(1, x.nbytes, data=x.tobytes(), data_valid=True),
        ],
    )
    return path, d


# ------------------------------------------------------------------ 1. FTZ & fast-math birth causes
def test_ftz_and_fastmath_birth_causes():
    # FTZ subnormal divisor in binary32
    assert _birth_cause("fdiv", "", "float", [1.0, 1e-40], INF) == "division by zero (FTZ)"
    assert _birth_cause("fdiv", "", "float", [0.0, 1e-40], NAN) == "0/0 (FTZ)"
    assert _birth_cause("frem", "", "float", [1.0, 1e-40], NAN) == "remainder by zero (FTZ)"
    # Plain zero stays plain without "(FTZ)"
    assert _birth_cause("fdiv", "", "float", [1.0, 0.0], INF) == "division by zero"
    assert _birth_cause("fdiv", "", "float", [0.0, 0.0], NAN) == "0/0"

    # Fast-math reciprocal overflow: 0.0 * rcp(tiny_half) = 0 * Inf = NaN (must NOT be refused!)
    assert _birth_cause("fdiv", "", "half", [0.0, 1e-5], NAN, fast=True) == "fast-math reciprocal overflow"
    assert _birth_cause("fdiv", "", "float", [1e38, 0.1], INF, fast=True) == "overflow (fast-math)"

    # air.divide / air.fast_divide
    assert _birth_cause("call", "air.fast_divide.f32", "float", [1.0, 1e-40], INF) == "division by zero (FTZ)"
    assert _birth_cause("call", "air.divide.f32", "float", [1.0, 0.0], INF) == "division by zero"
    assert _birth_cause("call", "air.divide.f32", "float", [0.0, 0.0], NAN) == "0/0"

    # air.rsqrt
    assert _birth_cause("call", "air.fast_rsqrt.f32", "float", [-4.0], NAN) == "rsqrt of a negative"
    assert _birth_cause("call", "air.fast_rsqrt.f32", "float", [1e-40], INF) == "division by zero (FTZ)"
    assert _birth_cause("call", "air.rsqrt.f32", "float", [0.0], INF) == "division by zero"

    # air.convert (float-to-float and int-to-float overflow)
    assert _birth_cause("call", "air.convert.f.f16.f.f32", "half", [1e5], INF) == "overflow"
    assert _birth_cause("call", "air.convert.f.f16.s.i32", "half", [100000], INF) == "overflow"

    # Transcendentals
    assert _birth_cause("call", "air.log.f32", "float", [-4.0], NAN) == "log of a negative"
    assert _birth_cause("call", "air.log2.f32", "float", [1e-40], -INF) == "log of zero (FTZ)"
    assert _birth_cause("call", "air.exp2.f32", "float", [200.0], INF) == "overflow"
    assert _birth_cause("call", "air.asin.f32", "float", [2.0], NAN) == "domain error"


def test_births_end_to_end_rsqrt_log_convert_and_ftz():
    decls = """
declare float @air.fast_rsqrt.f32(float)
declare half @air.convert.f.f16.f.f32(float)
"""
    # FTZ subnormal division in leaneval --births
    path, d = _dispatch(LOAD + "  %v = fdiv float 1.0, %x\n" + STORE, "", [1e-40, 2.0, 3.0, 4.0])
    births, notes = nan.nan_births(d, path)
    assert not [n for n in notes if "stopped" in n], notes
    assert len(births) == 1 and births[0]["cause"] == "division by zero (FTZ)"

    # air.fast_rsqrt on negative operand -> "rsqrt of a negative"
    path, d = _dispatch(LOAD + "  %v = call float @air.fast_rsqrt.f32(float %x)\n" + STORE, decls,
                        [-4.0, 1.0, 4.0, 9.0])
    births, notes = nan.nan_births(d, path)
    assert not [n for n in notes if "stopped" in n], notes
    assert len(births) == 1 and births[0]["cause"] == "rsqrt of a negative" and births[0].get("fast") is True

    # air.convert.f.f16.f.f32 overflow -> "overflow"
    path, d = _dispatch(
        LOAD + "  %h = call half @air.convert.f.f16.f.f32(float %x)\n  %v = fpext half %h to float\n" + STORE,
        decls, [1e5, 1.0, 2.0, 3.0],
    )
    births, notes = nan.nan_births(d, path)
    assert not [n for n in notes if "stopped" in n], notes
    assert len(births) == 1 and births[0]["cause"] == "overflow"

    # Clean twin: no births
    path, d = _dispatch(LOAD + "  %v = call float @air.fast_rsqrt.f32(float %x)\n" + STORE, decls,
                        [1.0, 4.0, 9.0, 16.0])
    births, _ = nan.nan_births(d, path)
    assert births == []


# --------------------------------------------------------------- 2. Shadow-precision extensions
def test_shadow_tracks_air_convert_float_roundtrip_and_clean_twin():
    decls = """
declare half @air.convert.f.f16.f.f32(float)
declare float @air.convert.f.f32.f.f16(half)
"""
    body = (
        LOAD
        + "  %h = call half @air.convert.f.f16.f.f32(float %x)\n"
        + "  %e = call float @air.convert.f.f32.f.f16(half %h)\n"
        + "  %v = fsub float %e, %x\n"
        + STORE
    )
    # Buggy: 1.0001 rounds to 1.0 in half; shadow survives air.convert so (%e - %x) catches 24-bit loss
    path, d = _dispatch(body, decls, [1.0001, 1.0002, 1.0003, 1.0004])
    fs, notes = precision.shadow_run(path, d)
    assert not [n for n in notes if "stopped" in n], notes
    assert len(fs) == 1 and fs[0].kind == "precision-loss" and fs[0].tier == SUSPECT
    assert fs[0].details["bits"] >= 23

    # Clean twin: exact half values lose 0 bits through air.convert
    path, d = _dispatch(body, decls, [1.0, 2.0, 4.0, 8.0])
    clean_fs, clean_notes = precision.shadow_run(path, d)
    assert not [n for n in clean_notes if "stopped" in n], clean_notes
    assert clean_fs == []


def test_shadow_tracks_air_divide_rsqrt_and_transcendentals():
    decls = """
declare float @air.divide.f32(float, float)
declare float @air.rsqrt.f32(float)
declare float @air.sin.f32(float)
"""
    # air.divide keeps exact rational shadow: (x / 41.0) * 41.0 - x != 0 in binary32 (exact 0)
    div_body = (
        LOAD
        + "  %a = call float @air.divide.f32(float %x, float 41.0)\n"
        + "  %b = fmul float %a, 41.0\n"
        + "  %v = fsub float %b, %x\n"
        + STORE
    )
    path, d = _dispatch(div_body, decls, [1.0, 2.0, 4.0, 8.0])
    fs, notes = precision.shadow_run(path, d)
    assert not [n for n in notes if "stopped" in n], notes
    assert len(fs) == 1 and fs[0].details["shadow"] == "exact"

    # Clean twin: dividing by 4.0 is exact in binary32
    clean_div_body = (
        LOAD
        + "  %a = call float @air.divide.f32(float %x, float 4.0)\n"
        + "  %b = fmul float %a, 4.0\n"
        + "  %v = fsub float %b, %x\n"
        + STORE
    )
    path, d = _dispatch(clean_div_body, decls, [1.0, 2.0, 4.0, 8.0])
    assert precision.shadow_run(path, d)[0] == []

    # air.rsqrt propagates shadow so rsqrt(x)^2 * x - 1.0 catches precision loss
    rsqrt_body = (
        LOAD
        + "  %r = call float @air.rsqrt.f32(float %x)\n"
        + "  %r2 = fmul float %r, %r\n"
        + "  %p = fmul float %r2, %x\n"
        + "  %v = fsub float %p, 1.0\n"
        + STORE
    )
    path, d = _dispatch(rsqrt_body, decls, [3.0, 5.0, 7.0, 11.0])
    fs, notes = precision.shadow_run(path, d)
    assert not [n for n in notes if "stopped" in n], notes
    assert len(fs) == 1 and fs[0].kind == "precision-loss"

    # air.sin propagates shadow: sin(x + 1e8 - 1e8) vs sin(x)
    sin_body = (
        LOAD
        + "  %s = call float @air.sin.f32(float %x)\n"
        + "  %a = fadd float %s, 1.0e8\n"
        + "  %v = fsub float %a, 1.0e8\n"
        + STORE
    )
    path, d = _dispatch(sin_body, decls, [0.3, 0.7, 1.1, 1.4])
    fs, notes = precision.shadow_run(path, d)
    assert not [n for n in notes if "stopped" in n], notes
    assert len(fs) == 1 and fs[0].details["cause"] == "cancellation"

    # Precision.causeOf attributes FTZ reciprocal underflow on float fdiv/divide to "underflow"
    (site_ans,) = nanlean.ask([{
        "op": "site", "name": "fdiv", "kind": "float", "k": 12,
        "n": 4, "bad": 4, "cross": 4,
        "worst": {
            "vals": [nanlean.bits(1e10), nanlean.bits(3e38)],
            "shs": [[10**10, 1], [3 * 10**38, 1]],
            "x": nanlean.bits(0.0),
            "s": [1, 3 * 10**28],
        },
    }])
    assert site_ans["report"] is True and site_ans["cause"] == "underflow" and site_ans["exact"] is True
