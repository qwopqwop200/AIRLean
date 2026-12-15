"""`coverage --support` in Lean (lean/AIRLean/Coverage/Support.lean, coveragecheck's "support"
request) against the former Python scan (tests/support_ref.py: the interpreter compiles each
function and lists what it compiles to a stop). They agree but for the differences
`_lean_of` lists: the Lean finder binds textures and
samplers, models `air.sincos` as the interpreter does (6c47b0d3), does not model coherent device
loads and stores, and names an unknown collective as one."""
from __future__ import annotations

import re
from pathlib import Path

import pytest

from airlean import coverage as C
from air_ref.ast import Unsupported
from air_ref.parse import build_index, load_kernel
from support_ref import kernel_support
from test_sem_ir import DECLS, DL, HDR, MD

pytestmark = pytest.mark.lean

TESTS = Path(__file__).parent

#: (body, declarations) of handwritten kernels: one construct each
CASES = {
    "unknown_air": ("  %a = call float @air.frobnicate.f32(float 1.0)\n",
                    "declare float @air.frobnicate.f32(float)\n"),
    "unknown_air_int": ("  %a = call i32 @air.frobnicate.i32(i32 1)\n",
                        "declare i32 @air.frobnicate.i32(i32)\n"),
    "unknown_llvm": ("  %a = call float @llvm.minimum.f32(float 1.0, float 2.0)\n",
                     "declare float @llvm.minimum.f32(float, float)\n"),
    "external": ("  %a = call i32 @foo(i32 1)\n", "declare i32 @foo(i32)\n"),
    "modelled": ("  %a = call float @air.fmax.f32(float 1.0, float 2.0)\n"
                 "  %b = call i32 @air.max.s.i32(i32 1, i32 2)\n"
                 "  %c = call float @llvm.fma.f32(float 1.0, float 2.0, float 3.0)\n"
                 "  %d = call i32 @air.simd_sum.i32(i32 1)\n",
                 "declare float @air.fmax.f32(float, float)\ndeclare i32 @air.max.s.i32(i32, i32)\n"
                 "declare float @llvm.fma.f32(float, float, float)\ndeclare i32 @air.simd_sum.i32(i32)\n"),
    "collective": ("  %a = call float @air.simd_frob.f32(float 1.0)\n",
                   "declare float @air.simd_frob.f32(float)\n"),
    "sincos": ("  %a = call float @air.sincos.f32(float 1.0, float* null)\n",
               "declare float @air.sincos.f32(float, float*)\n"),
    "coherent": ("  %a = call i32 @air.load.system_coherent.volatile.i32.p1i32(i32 addrspace(1)* %out)\n",
                 "declare i32 @air.load.system_coherent.volatile.i32.p1i32(i32 addrspace(1)*)\n"),
    "device_copy": ("  %p = bitcast i32 addrspace(1)* %out to i8 addrspace(1)*\n"
                    "  %q = bitcast i32 addrspace(1)* %in to i8 addrspace(1)*\n"
                    "  call void @llvm.memcpy.p1i8.p1i8.i64(i8 addrspace(1)* %p, i8 addrspace(1)* %q, i64 4, i1 false)\n",
                    "declare void @llvm.memcpy.p1i8.p1i8.i64(i8 addrspace(1)*, i8 addrspace(1)*, i64, i1)\n"),
    "indirect": ("  %f = bitcast i32 (i32)* @g to i32 (i32)*\n  %a = call i32 %f(i32 1)\n",
                 "define i32 @g(i32 %x) {\n  ret i32 %x\n}\n"),
    "callee": ("  %a = call i32 @g(i32 1)\n",
               "define i32 @g(i32 %x) {\n  %y = call i32 @bar(i32 %x)\n  ret i32 %y\n}\n"
               "declare i32 @bar(i32)\n"),
    "unreached": ("", "define i32 @g(i32 %x) {\n  %y = call i32 @bar(i32 %x)\n  ret i32 %y\n}\n"
                      "declare i32 @bar(i32)\n"),
}


def _lean_of(py: list) -> list:
    """What Lean lists where the Python scan listed `py`."""
    out = set()
    for x in py:
        if x in ("kernel argument kind 'texture'", "kernel argument kind 'sampler'"):
            continue                                    # the Lean finder binds them
        m = re.fullmatch(r"intrinsic (air\.(?:simd|quad)_.*)", x)
        out.add(f"collective {m[1]}" if m else x)
    return sorted(out)


def _lean_only(lean: list) -> list:
    """Without what only the Lean finder stops at: coherent device loads and stores
    (`GroupEval.callY` models no call with a device pointer but copies and fills)."""
    return [x for x in lean if not x.startswith(("intrinsic air.load.system_coherent.",
                                                 "intrinsic air.store.system_coherent."))]


def test_handwritten_kernels(tmp_path):
    files = []
    for name, (body, extra) in CASES.items():
        p = tmp_path / f"{name}.ll"
        p.write_text(DL + HDR + body + "  ret void\n}\n" + extra + DECLS + MD)
        files.append((p, None))
    got = dict(zip(CASES, C.lean_support(files)))
    for name, f in zip(CASES, files):
        py = kernel_support(load_kernel(str(f[0]), "k"), "k")
        lean = got[name]["k"]
        assert _lean_only(lean) == _lean_of(py), name
    assert got["sincos"]["k"] == []       # modelled by the Lean finder too (6c47b0d3)
    assert got["collective"]["k"] == ["collective air.simd_frob.f32"]
    assert got["coherent"]["k"] == ["intrinsic air.load.system_coherent.volatile.i32.p1i32"]
    assert got["modelled"]["k"] == got["unreached"]["k"] == got["device_copy"]["k"] == []
    assert got["callee"]["k"] == [C.lean_support([(tmp_path / "external.ll", None)])[0]["k"][0]
                                  .replace("foo", "bar")]


def test_shipped_ll_files():
    """Every .ll file the tests ship: the same constructs per kernel (but `_lean_of`). A file
    the Python parser refuses (an undefined global) is read by Lean."""
    lls = sorted(TESTS.rglob("*.ll"))
    got = C.lean_support([(p, None) for p in lls])
    seen = 0
    for p, r in zip(lls, got):
        assert isinstance(r, dict), (p, r)
        idx = build_index(str(p), use_cache=False)
        assert sorted(r) == sorted(idx.kernels), p
        for k in idx.kernels:
            try:
                py = kernel_support(load_kernel(str(p), k), k)
            except Unsupported:     # the Python parser's limits (an undefined global)
                continue
            assert _lean_only(r[k]) == _lean_of(py), (p, k)
            seen += 1
    assert seen >= 80


def test_parse_failure_is_a_result(tmp_path):
    p = tmp_path / "bad.ll"
    p.write_text("define void @k( {\n")
    assert C.support_scan([p])[0] == {"bad.ll": [C.support_scan([p])[0]["bad.ll"][0]]}
    assert C.support_scan([p])[0]["bad.ll"][0].startswith("parse: parse error at line")
