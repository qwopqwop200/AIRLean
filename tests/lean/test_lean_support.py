"""`coverage --support` in Lean (lean/AIRLean/Coverage/Support.lean, coveragecheck's "support"
request) pinned against frozen Lean answers in tests/fixtures/lean_answers/support.json (E11)."""
from __future__ import annotations

import json
from pathlib import Path

import pytest

from airlean import coverage as C
from test_sem_ir import DECLS, DL, HDR, MD

pytestmark = pytest.mark.lean

TESTS = Path(__file__).parents[1]
FROZEN = json.loads((TESTS / "fixtures" / "lean_answers" / "support.json").read_text())

#: (body, declarations) of handwritten kernels: one construct each
CASES = {
    "unknown_air": ("  %a = call float @air.frobnicate.f32(float 1.0)\n",
                    "declare float @air.frobnicate.f32(float)\n"),
    "unknown_air_int": ("  %a = call i32 @air.frobnicate.i32(i32 1)\n",
                        "declare i32 @air.frobnicate.i32(i32)\n"),
    "unknown_llvm": ("  %a = call float @llvm.frobnicate.f32(float 1.0, float 2.0)\n",
                     "declare float @llvm.frobnicate.f32(float, float)\n"),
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


def test_handwritten_kernels(tmp_path):
    files = []
    for name, (body, extra) in CASES.items():
        p = tmp_path / f"{name}.ll"
        p.write_text(DL + HDR + body + "  ret void\n}\n" + extra + DECLS + MD)
        files.append((p, None))
    got = dict(zip(CASES, C.lean_support(files)))
    assert got["unknown_air"]["k"] == ["intrinsic air.frobnicate.f32"]
    assert got["unknown_air_int"]["k"] == ["intrinsic air.frobnicate.i32"]
    assert got["unknown_llvm"]["k"] == ["intrinsic llvm.frobnicate.f32"]
    assert got["external"]["k"] == [
        "external function foo, defined outside the kernel's AIR "
        "(a dynamic library or a linked function the recorder did not record)"
    ]
    assert got["sincos"]["k"] == []       # modelled by the Lean finder too (6c47b0d3)
    assert got["collective"]["k"] == ["collective air.simd_frob.f32"]
    assert got["coherent"]["k"] == []    # modelled by F1 (system_coherent)
    assert got["modelled"]["k"] == got["unreached"]["k"] == got["device_copy"]["k"] == []
    assert got["indirect"]["k"] == ["indirect call (a function pointer the recording does not resolve)"]
    assert got["callee"]["k"] == [got["external"]["k"][0].replace("foo", "bar")]


def test_shipped_ll_files():
    """Every shipped .ll file matches its frozen Lean `coverage --support` answer."""
    import leandiff
    cdir = leandiff.corpus_dir()
    items = [(str(p.relative_to(TESTS)), p) for p in sorted(TESTS.rglob("*.ll"))]
    items += [(f"data/leandiff/{p.relative_to(cdir)}", p) for p in sorted(cdir.rglob("*.ll"))]
    got = {k: g for (k, _), g in zip(items, C.lean_support([(p, None) for _, p in items]))}
    assert got == FROZEN
