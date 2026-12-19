"""Shadow-precision mode (airlean/checks/precision.py) on handwritten AIR: planted
losses and their clean twins, searched by the Lean evaluator (`leaneval --precision`). The
helpers of the former Python search (tests/nan_search_reference.py, the reference of
tests/lean/test_lean_nan_search.py) are checked here too."""
from __future__ import annotations

from fractions import Fraction

import numpy as np
from air_ref import air_file
from air_ref.parse import parse_module
from nan_search_reference import MAX_BITS, Approx, _shadow, loses, lost
from test_sem_ir import DL

from airlean.checks.precision import shadow_run
from airlean.dispatch import SUSPECT, BufferBinding, Dispatch

HDR = "define void @k(float addrspace(1)* %out, float addrspace(1)* %in, i32 %gid) {\n"
MD = """
!air.kernel = !{!0}
!0 = !{void (float addrspace(1)*, float addrspace(1)*, i32)* @k, !1, !2}
!1 = !{}
!2 = !{!3, !4, !5}
!3 = !{i32 0, !"air.buffer", !"air.location_index", i32 0, i32 1, !"air.read_write", !"air.address_space", i32 1, !"air.arg_type_size", i32 4, !"air.arg_type_align_size", i32 4, !"air.arg_type_name", !"float", !"air.arg_name", !"out"}
!4 = !{i32 1, !"air.buffer", !"air.location_index", i32 1, i32 1, !"air.read", !"air.address_space", i32 1, !"air.arg_type_size", i32 4, !"air.arg_type_align_size", i32 4, !"air.arg_type_name", !"float", !"air.arg_name", !"in"}
!5 = !{i32 2, !"air.thread_position_in_grid", !"air.arg_type_name", !"uint", !"air.arg_name", !"gid"}
"""
STORE = """  %p = getelementptr inbounds float, float addrspace(1)* %out, i32 %gid
  store float %v, float addrspace(1)* %p, align 4
  ret void"""
LOAD = """  %q = getelementptr inbounds float, float addrspace(1)* %in, i32 %gid
  %x = load float, float addrspace(1)* %q, align 4
"""


def run(body, inp=(0.3, 1.7, 2.9, 3.3)):
    x = np.array(inp, np.float32)
    n = len(x)
    m = parse_module(DL + HDR + body + "\n}\n" + MD, "t.ll")
    d = Dispatch(kernel="k", dispatch_kind="threads", grid=(n, 1, 1), threads_per_threadgroup=(n, 1, 1),
                 buffers=[BufferBinding(0, 4 * n, data=bytes(4 * n), data_valid=True),
                          BufferBinding(1, x.nbytes, data=x.tobytes(), data_valid=True)])
    fs, notes = shadow_run(air_file(m), d)
    assert not [s for s in notes if "stopped" in s], notes
    assert all(f.tier == SUSPECT and f.kind == "precision-loss" for f in fs)
    return fs


def test_lost_bits():
    assert lost(1.0, 1.0, "float") == 0.0
    assert lost(1.0, 1.0 + 2.0 ** -24, "float") == 0.0          # half an ulp
    assert lost(1.0, 1.0 + 2.0 ** -12, "float") == 12.0
    assert lost(0.0, 3.0, "float") == 24.0                        # capped at p
    assert lost(0.0, 1e-40, "float") == 0.0                       # below the smallest normal
    assert lost(float("inf"), 1.0, "half") == 0.0                 # not judged


def test_cancellation_after_absorption():
    fs = run(LOAD + "  %a = fadd float %x, 1.0e8\n  %v = fsub float %a, 1.0e8\n" + STORE)
    assert [(f.details["cause"], f.line) for f in fs] == [("cancellation", DL.count("\n") + 5)]
    assert fs[0].details["bits"] == 24 and fs[0].details["lossy"] == 4


def test_cancellation_beyond_binary64():
    """The shadow is exact: x + 2^100 - 2^100 is x, which a binary64 shadow (53 bits) loses."""
    fs = run(LOAD + "  %a = fadd float %x, 0x4630000000000000\n  %v = fsub float %a, 0x4630000000000000\n" + STORE)
    assert [(f.details["cause"], f.details["shadow"]) for f in fs] == [("cancellation", "exact")]
    assert fs[0].details["bits"] == 24 and fs[0].details["result"] == 0.0
    assert fs[0].details["exact"] in np.array((0.3, 1.7, 2.9, 3.3), np.float32).tolist()


def test_shadow_exact_and_estimates():
    assert _shadow("fmul", [0.1, 3.0]) == Fraction(0.1) * 3                  # not 0.30000000000000004
    assert _shadow("fdiv", [1.0, 3.0]) == Fraction(1, 3)
    assert _shadow("fma", [0.1, 0.1, -0.01]) == Fraction(0.1) ** 2 - Fraction(0.01)
    assert type(_shadow("exp", [Fraction(1)])) is Approx                     # no rational value
    assert type(_shadow("fadd", [Approx(1.0), 2.0])) is Approx               # from an estimate
    big = Fraction(1, 3) ** (MAX_BITS // 2)
    assert type(_shadow("fmul", [big, big])) is Approx                       # past MAX_BITS


def test_loses_is_exact():
    # 1 + 2^-12 + 2^-80 against 1: 2^-12 is exactly the 12-bit threshold (2^(k-1) ulp, ulp 2^-23)
    s = 1 + Fraction(1, 2 ** 12)
    assert loses(1.0, s, "float", 12) and not loses(1.0, s - Fraction(1, 2 ** 80), "float", 12)
    assert not loses(1.0, s, "float", 13) and loses(1.0, s, "float", 0)


def test_cancellation_clean_twin():
    assert run(LOAD + "  %a = fadd float %x, 1.0\n  %v = fsub float %a, 1.0\n" + STORE) == []


LOOP = """entry:
  br label %loop
loop:
  %i = phi i32 [0, %entry], [%i1, %loop]
  %acc = phi {t} [0.0, %entry], [%acc1, %loop]
  %acc1 = fadd {t} %acc, {one}
  %i1 = add i32 %i, 1
  %c = icmp ult i32 %i1, 4096
  br i1 %c, label %loop, label %done
done:
  %v = {ext}
""" + STORE


def test_half_accumulation():
    # a running half sum stalls at 2048 (1.0 is absorbed): 4096 exact
    fs = run(LOOP.format(t="half", one="0xH3C00", ext="fpext half %acc1 to float"), inp=(0.0,))
    assert [f.details["cause"] for f in fs] == ["accumulation"]
    assert fs[0].details["result"] == 2048.0 and fs[0].details["exact"] > 2048.0


def test_float_accumulation_clean_twin():
    assert run(LOOP.format(t="float", one="1.0", ext="fadd float %acc1, 0.0"), inp=(0.0,)) == []
