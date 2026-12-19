"""The measured math tables in Lean (lean/AIRLean/Sem/MathTab.lean) against the interpreter
(tests/sem_ref/mathtab.py, intrinsics._tab_exact), GPU-free, on a synthetic table file:

* the models give the same bits for every tabled function on edge and random inputs;
* the taint monitor (`monitorcheck --math`) and the interpreter decide the same calls exact: an
  index computed from a tabled value is DEFINITE where the call is computed as the table says
  and SUSPECT where the back end may rewrite it (or without tables).
"""
from __future__ import annotations

import json
import subprocess

import leandiff
import numpy as np
import pytest
from air_ref.parse import parse_module
from sem_ref import SemOptions, mathtab, run_dispatch
from sem_ref.layout import f16_bits, f16_from_bits, f32_bits, f32_from_bits
from test_lean_monitor import monitorcheck  # noqa: F401 - fixture
from test_sem_ir import DECLS, DL, HDR

from airlean.dispatch import DEFINITE, SUSPECT, BufferBinding, Dispatch

pytestmark = pytest.mark.lean


def synthetic() -> bytes:
    """A well-formed table file of random tables."""
    rng = np.random.default_rng(7)
    n23 = mathtab.N23
    half = rng.integers(0, 1 << 16, mathtab.N16 * len(mathtab.HALF_FNS), dtype=np.uint16)
    off = rng.integers(0, 3, 2 * n23, dtype=np.uint8)
    step = np.ones(n23, np.uint8)              # T[i] in [1, 2): the steps sum to < 2^23
    step[0] = 0
    k = rng.choice(np.arange(1, n23), 20000, replace=False)
    step[k[:10000]], step[k[10000:]] = 0, 2
    return mathtab.MAGIC + half.astype("<u2").tobytes() + mathtab._pack2(off) + mathtab._pack2(step)


@pytest.fixture(scope="module")
def tab(tmp_path_factory):
    b = synthetic()
    p = tmp_path_factory.mktemp("mathtab") / "tab.bin"
    p.write_bytes(b)
    return p, mathtab.Tables(b)


def test_models_match_interpreter(monitorcheck, tab):  # noqa: F811
    """MathTab.fn? against mathtab.Tables, bit for bit."""
    path, t = tab
    rng = np.random.default_rng(1)
    f32 = [0, 0x80000000, 1, 0x807FFFFF, 0x800000, 0x3F800000, 0x7F7FFFFF, 0x7F800000, 0xFF800000,
           0x7FC00000, 0x33000000, 0xB3800000, 0x34000000, 0xB4000000, 0x42FF0000, 0x43000000,
           0xC3200000, 0xC3800000, 0xC2FC0000, 0xC2FE0000, 0xBF800000, 0x3F7FFFFF, 0x00FFFFFF]
    f32 += rng.integers(0, 1 << 32, 3000).tolist()
    f32 += [int(x) for x in (rng.uniform(-170, 130, 3000).astype(np.float32).view(np.uint32))]
    h16 = [0, 0x8000, 1, 0x3C00, 0x7C00, 0xFC00, 0x7E00, 0xFFFF] + rng.integers(0, 1 << 16, 200).tolist()
    exp2p = t.exp2_of_product
    py = {"fast_rsqrt": t.rsqrt, "fast_sqrt": t.sqrt, "exp2": t.exp2, "fast_exp2": t.exp2,
          "fast_exp": exp2p(mathtab.LOG2E), "fast_exp10": exp2p(mathtab.LOG2_10)}
    qs = [(f"air.{f}.f32", x) for f in mathtab.F32_FNS for x in f32] + \
         [(f"air.{f}.f16", x) for f in mathtab.HALF_FNS for x in h16]
    r = subprocess.run([str(monitorcheck), "--math", str(path), "--eval"], capture_output=True,
                       text=True, input="".join(f"{n} {x}\n" for n, x in qs), timeout=600)
    assert r.returncode == 0, r.stderr[-1000:]
    got = r.stdout.split()

    def want(n, x):
        fam = n.split(".")[1]
        if n.endswith("f16"):
            return f16_bits(f16_from_bits(int(t.half[fam][x])))
        return f32_bits(py[fam](f32_from_bits(x)))
    bad = [(n, hex(x), g, hex(want(n, x))) for (n, x), g in zip(qs, got) if g != str(want(n, x))]
    assert len(got) == len(qs) and bad == [], bad[:5]


# out[gid + 8 or 9] = 1 (past the end either way), 8 when the tabled value is not NaN
HEAD = """  %ip = getelementptr inbounds i32, i32 addrspace(1)* %in, i32 %gid
  %v = load i32, i32 addrspace(1)* %ip, align 4
  %hb = trunc i32 %v to i16
  %h = bitcast i16 %hb to half
  %f = sitofp i32 %v to float
"""
TAIL = """  %c = fcmp ord {ty} %r, {zero}
  %o = select i1 %c, i32 8, i32 9
  %a = add i32 %gid, %o
  %op = getelementptr inbounds i32, i32 addrspace(1)* %out, i32 %a
  store i32 1, i32 addrspace(1)* %op, align 4
  ret void"""
FDECLS = """declare half @air.exp.f16(half)
declare half @air.log.f16(half)
declare float @air.fast_exp.f32(float)
declare float @air.fast_sqrt.f32(float)
declare float @air.fast_rsqrt.f32(float)
declare float @air.exp2.f32(float)
"""
MD = """
!air.kernel = !{!0}
!air.compile_options = !{!6}
!0 = !{void (i32 addrspace(1)*, i32 addrspace(1)*, i32)* @k, !1, !2}
!1 = !{}
!2 = !{!3, !4, !5}
!3 = !{i32 0, !"air.buffer", !"air.location_index", i32 0, i32 1, !"air.read_write", !"air.address_space", i32 1, !"air.arg_type_size", i32 4, !"air.arg_type_align_size", i32 4, !"air.arg_type_name", !"int", !"air.arg_name", !"out"}
!4 = !{i32 1, !"air.buffer", !"air.location_index", i32 1, i32 1, !"air.read", !"air.address_space", i32 1, !"air.arg_type_size", i32 4, !"air.arg_type_align_size", i32 4, !"air.arg_type_name", !"int", !"air.arg_name", !"in"}
!5 = !{i32 2, !"air.thread_position_in_grid", !"air.arg_type_name", !"uint", !"air.arg_name", !"gid"}
!6 = !{!"air.compile.denorms_disable"}
"""
H, F = ("half", "0xH0000"), ("float", "0.0")
CASES = {
    "half exp": ("  %r = call half @air.exp.f16(half %h)\n", H, DEFINITE),
    "fast sqrt": ("  %r = call float @air.fast_sqrt.f32(float %f)\n", F, DEFINITE),
    "fast rsqrt of a negated sum": ("  %s = fadd float %f, 1.0\n  %n = fneg float %s\n"
                                    "  %r = call float @air.fast_rsqrt.f32(float %n)\n", F, DEFINITE),
    "exp2": ("  %r = call float @air.exp2.f32(float %f)\n", F, DEFINITE),
    "fast exp of a sum": ("  %s = fadd float %f, 1.0\n  %r = call float @air.fast_exp.f32(float %s)\n",
                          F, DEFINITE),
    # the back end may fold a factor into exp's own product, or rewrite the call with its use
    "fast exp of a product": ("  %s = fmul float %f, 3.0\n"
                              "  %r = call float @air.fast_exp.f32(float %s)\n", F, SUSPECT),
    "fast exp of a sum of a product": ("  %m = fmul float %f, 3.0\n  %s = fadd float %m, 1.0\n"
                                       "  %r = call float @air.fast_exp.f32(float %s)\n", F, SUSPECT),
    "exp of exp": ("  %e = call half @air.exp.f16(half %h)\n"
                   "  %r = call half @air.log.f16(half %e)\n", H, SUSPECT),
    "sqrt divided": ("  %q = call float @air.fast_sqrt.f32(float %f)\n"
                     "  %r = fdiv float 1.0, %q\n", F, SUSPECT),
    "sqrt in a fast product": ("  %q = call float @air.fast_sqrt.f32(float %f)\n"
                               "  %r = fmul fast float %q, %f\n", F, SUSPECT),
    "a constant operand": ("  %r = call float @air.fast_sqrt.f32(float 2.0)\n", F, SUSPECT),
    "sqrt of a converted half": ("  %e = fpext half %h to float\n"
                                 "  %r = call float @air.fast_sqrt.f32(float %e)\n", F, SUSPECT),
}


def _module(body, ty, zero):
    return parse_module(DL + HDR + HEAD + body + TAIL.format(ty=ty, zero=zero) + "\n}\n" + FDECLS
                        + DECLS + MD, "t.ll")


@pytest.mark.parametrize("name", CASES)
@pytest.mark.parametrize("tables", [True, False])
def test_interpreter_and_monitor_agree(monitorcheck, tab, monkeypatch, tmp_path, name, tables):  # noqa: F811
    path, t = tab
    body, (ty, zero), tier = CASES[name]
    monkeypatch.setattr(mathtab, "tables", lambda: t if tables else None)
    m = _module(body, ty, zero)
    n = 4
    d = Dispatch(kernel="k", dispatch_kind="threads", grid=(n, 1, 1), threads_per_threadgroup=(n, 1, 1),
                 buffers=[BufferBinding(0, 4 * n, data=bytes(4 * n), data_valid=True),
                          BufferBinding(1, 4 * n, data=np.array([3, 15360, 100, 7], np.int32).tobytes(),
                                        data_valid=True)])
    r = run_dispatch(m, d, tg_sample="all")
    assert r.unsupported is None, r.unsupported
    want = tier if tables else SUSPECT
    assert {f.tier for f in r.findings if f.kind == "oob-write"} == {want}
    case = leandiff.export(tmp_path, m, d, "all", 100_000, 0, SemOptions())
    p = subprocess.run([str(monitorcheck), *(["--math", str(path)] if tables else [])],
                       input=f"{tmp_path / case}\n", capture_output=True, text=True, timeout=600)
    assert p.returncode == 0, p.stderr[-1000:]
    got = json.loads(p.stdout)
    assert got["status"] == "ok", got
    assert {f["tier"] for f in got["findings"] if f["kind"] == "oob-write"} == {want}
