"""Visible functions, function pointers, visible function tables and dynamic libraries:
stage B models a call only where the callee's AIR is known, and
says why it stops otherwise. A call through a recorded visible function table is made a direct
call of the recorded entry (lean/AIRLean/IR/Devirt.lean); a dynamic library's recorded source is
linked with the kernel. The kernels are tests/kernels/visible_calls.metal and PTR below;
GPU-free tests use synthetic dispatches, the gpu test records a small PyObjC program."""
from __future__ import annotations

import struct
import sys
from pathlib import Path

import numpy as np
import pytest

from airlean.analyze import analyze_dispatches
from airlean.dispatch import DEFINITE, SUSPECT, BufferBinding, BytesBinding, Dispatch
from airlean.engine.pipeline import compile_flags_for_options

K = Path(__file__).parents[1] / "kernels"
SRC = (K / "visible_calls.metal").read_text()
# calls through function pointers: the callee is chosen at run time; each kernel stores
# out[g + off] before its call
PTR = r"""#include <metal_stdlib>
using namespace metal;

[[visible]] int twice(int x) { return 2 * x; }
[[visible]] int inc(int x) { return x + 1; }

// a select of two [[visible]] functions linked with MTLLinkedFunctions
kernel void vis_pointer(device const int* x [[buffer(0)]], device int* out [[buffer(1)]],
                        constant uint& off [[buffer(2)]], uint g [[thread_position_in_grid]]) {
    out[g + off] = 1;
    int (*f)(int) = (g & 1) ? twice : inc;
    out[g] = f(x[g]);
}

// an entry of a visible function table
kernel void vis_table(device const int* x [[buffer(0)]], device int* out [[buffer(1)]],
                      constant uint& off [[buffer(2)]],
                      visible_function_table<int(int)> t [[buffer(3)]], uint g [[thread_position_in_grid]]) {
    out[g + off] = 1;
    out[g] = t[g & 1](x[g]);
}

[[visible]] int at(device const int* p, uint i) { return p[i]; }
[[visible]] int far(device const int* p, uint i) { return p[i + 100000]; }

// the entry `off` (and, for g >= 32, the next one): what the call reads depends on the table
kernel void vis_table_read(device const int* x [[buffer(0)]], device int* out [[buffer(1)]],
                           constant uint& off [[buffer(2)]],
                           visible_function_table<int(device const int*, uint)> t [[buffer(3)]],
                           uint g [[thread_position_in_grid]]) {
    out[g] = t[off + (g >= 32)](x, g);
}
"""
FAR = 100000            # out[g + FAR], x[g + FAR]: out of bounds


def _dispatch(kernel: str, off: int, linked=(), origin="", src=SRC) -> Dispatch:
    x = np.arange(64, dtype=np.int32).tobytes()
    bufs = [BufferBinding(index=0, length=len(x), data=x, data_valid=True, buffer_id="100"),
            BufferBinding(index=1, length=256, data=bytes(256), data_valid=True, buffer_id="101")]
    extra = {"linked_functions": [dict(name=n, library_kind="source", source=src, compile_options={})
                                  for n in linked]} if linked else {}
    return Dispatch(kernel=kernel, dispatch_kind="threads", grid=(64, 1, 1), threads_per_threadgroup=(32, 1, 1),
                    buffers=bufs, bytes_args=[BytesBinding(2, struct.pack("<I", off))], source=src,
                    origin=f"rec:pid=1{origin}", extra=extra)


def _run(d: Dispatch):
    a = analyze_dispatches([d], gpu=False, workers=1)
    return [(f.kind, f.tier) for f in a.findings], [why for _k, why in a.not_analysed]


def test_language_versions_before_metal_3_name_the_platform():
    """MTLCompileOptions.new() records languageVersion 2.3; `-std=metal2.3` is not a standard."""
    assert compile_flags_for_options({"languageVersion": (2 << 16) | 3})[0] == "macos-metal2.3"
    assert compile_flags_for_options({"languageVersionStr": "3.1"})[0] == "metal3.1"
    # Metal options:nil ({}) defaults to fast math; explicit safe/false disables it.
    assert compile_flags_for_options({})[1] is True
    assert compile_flags_for_options({"fastMathEnabled": False})[1] is False
    assert compile_flags_for_options({"mathMode": 0})[1] is False
    _, _, extra = compile_flags_for_options({"preserveInvariance": True, "optimizationLevel": 1})
    assert "-fpreserve-invariance" in extra and "-Os" in extra


@pytest.mark.toolchain
def test_a_visible_function_of_the_kernels_own_library_is_joined():
    """The kernel's library defines rd and declares the reference the pipeline links: the
    reference is bound to that definition (metal-link refuses a second definition of rd)."""
    fs, why = _run(_dispatch("vis_direct", FAR, linked=["rd"], origin=" linked-functions"))
    assert fs == [("oob-read", DEFINITE)] and why == []
    assert _run(_dispatch("vis_direct", 0, linked=["rd"], origin=" linked-functions")) == ([], [])


@pytest.mark.toolchain
def test_a_function_of_another_library_under_the_kernels_name_is_linked():
    """When a pipeline links a function from another library with the same name as one in the
    kernel's library, link_visible renames the linked definition to avoid metal-link collisions
    and uses the linked library's implementation."""
    d_bug = _dispatch("vis_direct", 0, linked=["rd"], origin=" linked-functions")
    d_bug.extra["linked_functions"][0]["source"] = SRC.replace("p[i]", "p[i + 100000]")
    fs_bug, why_bug = _run(d_bug)
    assert fs_bug == [("oob-read", DEFINITE)] and why_bug == []

    d_ok = _dispatch("vis_direct", 0, linked=["rd"], origin=" linked-functions")
    d_ok.extra["linked_functions"][0]["source"] = SRC.replace("p[i]", "p[i] + 1")
    fs_ok, why_ok = _run(d_ok)
    assert fs_ok == [] and why_ok == []


def _table(kernel, off, entries, linked=("twice", "inc")):
    d = _dispatch(kernel, off, linked=linked, origin=" linked-functions function-table", src=PTR)
    d.extra["function_tables"] = [{"index": 3, "size": len(entries), "entries": entries}]
    return d


@pytest.mark.toolchain
def test_calls_through_function_pointers_are_resolved_when_linked():
    """A call through a select of linked [[visible]] function references is resolved dynamically
    when the selector is exact (DEFINITE); an unlinked function pointer stops the run (SUSPECT).
    A launch with a table the recorder could not describe is not analysed."""
    fs, why = _run(_dispatch("vis_pointer", FAR, linked=["twice", "inc"], origin=" linked-functions", src=PTR))
    assert fs == [("oob-write", DEFINITE)] and why == []
    fs, why = _run(_dispatch("vis_pointer", FAR, linked=[], origin=" linked-functions", src=PTR))
    assert fs == [("oob-write", SUSPECT)] and "indirect call" in why[0]
    fs, why = _run(_dispatch("vis_table", FAR, linked=["twice", "inc"],
                             origin=" linked-functions function-table(unsupported)", src=PTR))
    assert fs == [] and "function-table" in why[0]


@pytest.mark.toolchain
@pytest.mark.parametrize("engine", ["lean", "interpreter"])
def test_a_recorded_function_table_call_is_a_direct_call(engine, monkeypatch):
    """With the recorded entries, the call through the table runs the entry's function: the
    store before it is DEFINITE (Lean's monitor and witness replay run the module the calls were
    made direct in), and what the call reads depends on the entry."""
    if engine == "interpreter":
        from sem_ref import run_dispatch_ll
        monkeypatch.setattr("airlean.lean.stageb.run_dispatch", run_dispatch_ll)
    assert _run(_table("vis_table", FAR, ["twice", "inc"])) == ([("oob-write", DEFINITE)], [])
    assert _run(_table("vis_table", 0, ["twice", "inc"])) == ([], [])
    read = ("at", "far")
    assert _run(_table("vis_table_read", 0, ["at", "far"], read)) == ([("oob-read", DEFINITE)], [])
    assert _run(_table("vis_table_read", 0, ["at", "at"], read)) == ([], [])
    assert _run(_table("vis_table_read", 1, ["at", "far", "at"], read)) == ([("oob-read", DEFINITE)], [])


@pytest.mark.toolchain
@pytest.mark.parametrize("off, entries", [(0, ["at", None]), (1, ["at", "at"]), (0, ["at"])])
def test_an_unset_entry_or_an_index_outside_the_table_is_detected(off, entries):
    """A thread that calls an entry the recording has not set, or one past the table, with an
    exact index reports DEFINITE oob-read (null-access) verified by airlean-check."""
    fs, why = _run(_table("vis_table_read", off, entries, ("at", "far")))
    assert fs == [("oob-read", DEFINITE)] and why == []


@pytest.mark.toolchain
def test_a_table_entry_that_is_not_a_linked_function_is_refused():
    fs, why = _run(_table("vis_table", FAR, ["twice", "other"]))
    assert fs == [] and "other is not a linked function" in why[0]


def test_only_the_compilers_pattern_is_made_direct():
    """A table pointer used otherwise than as a callee (here stored) is left as it is."""
    from tables_ref import GET

    from airlean.engine.pipeline import devirtualize
    meta = ('!air.kernel = !{!0}\n!0 = !{void (%t addrspace(1)*, i32)* @k, !1, !2}\n!1 = !{}\n'
            '!2 = !{!3}\n!3 = !{i32 0, !"air.visible_function_table", !"air.location_index", i32 3, i32 1}\n')
    body = ("define void @k(%t addrspace(1)* %0, i32 %1) {\n"
            f"  %3 = tail call i8* @{GET}(%t addrspace(1)* %0, i32 %1)\n"
            "  %4 = bitcast i8* %3 to i32 (i32)*\n  %5 = tail call i32 %4(i32 %1)\nSTORE  ret void\n}\n")
    tables = [{"index": 3, "size": 1, "entries": ["f"]}]
    text, called = devirtualize(body.replace("STORE", "") + meta, "k", tables)
    assert called == {"f": ("i32", ["i32"])} and "switch i32 %1" in text and "call i32 @f(i32 %1)" in text
    assert '"air.arg_unused"' in text
    kept = body.replace("STORE", "  store i8* %3, i8** null\n") + meta
    assert devirtualize(kept, "k", tables) == (kept, {})


DYLIB = {"install_name": "/tmp/airlean-ext.metallib", "library_kind": "source",
         "source": "int ext_add(int x) { return x + 1; }", "compile_options": {"libraryType": 1}}


@pytest.mark.toolchain
def test_a_dynamic_library_call_stops_the_run_with_its_reason():
    """ext_add is defined in a dynamic library the recording does not describe: the run stops at
    the call. The store before it is reported, SUSPECT: Lean's monitor checks only complete
    runs."""
    fs, why = _run(_dispatch("vis_dylib", FAR))
    assert "external function _Z7ext_addi" in why[0] and "dynamic library" in why[0]
    assert fs == [("oob-write", SUSPECT)]


@pytest.mark.toolchain
@pytest.mark.parametrize("where", ["libraries", "preloaded_libraries"])
def test_a_recorded_dynamic_library_is_linked(where):
    """With the dynamic library's source recorded (MTLCompileOptions.libraries of the kernel's
    library, or the pipeline's preloadedLibraries), the call runs it: the run completes."""
    for off, want in ((FAR, [("oob-write", DEFINITE)]), (0, [])):
        d = _dispatch("vis_dylib", off)
        if where == "libraries":
            d.compile_options = {"libraries": [DYLIB]}
        else:
            d.extra["preloaded_libraries"] = [DYLIB]
        assert _run(d) == (want, [])
    d = _dispatch("vis_dylib", 0)
    d.extra["preloaded_libraries"] = [DYLIB, dict(DYLIB, source="int ext_add(int x) { return x; }")]
    assert "_Z7ext_addi is defined in more than one dynamic library" in _run(d)[1][0]


PROGRAM = r'''
import struct, sys
import Foundation, Metal as M
calls, pointers, dylib_path = sys.argv[1:4]
OFF = 64                        # out and x hold 64 ints
dev = M.MTLCreateSystemDefaultDevice(); q = dev.newCommandQueue()
opts = M.MTLCompileOptions.new()
opts.setLibraryType_(M.MTLLibraryTypeDynamic)
opts.setInstallName_(dylib_path)
dyl = dev.newDynamicLibrary_error_(dev.newLibraryWithSource_options_error_(
    "int ext_add(int x) { return x + 1; }", opts, None)[0], None)[0]
assert dyl.serializeToURL_error_(Foundation.NSURL.fileURLWithPath_(dylib_path), None)[0]
ko = M.MTLCompileOptions.new()
ko.setLibraries_([dyl])
lib = dev.newLibraryWithSource_options_error_(open(calls).read(), ko, None)[0]
plib = dev.newLibraryWithSource_options_error_(open(pointers).read(), None, None)[0]
x = dev.newBufferWithBytes_length_options_(struct.pack("<64i", *range(64)), 256, 0)
out = dev.newBufferWithLength_options_(256, 0)
# the same dynamic library loaded from its file, for a second build of the kernels
uo = M.MTLCompileOptions.new()
uo.setLibraries_([dev.newDynamicLibraryWithURL_error_(Foundation.NSURL.fileURLWithPath_(dylib_path), None)[0]])
ulib = dev.newLibraryWithSource_options_error_(open(calls).read(), uo, None)[0]
def pso(l, kernel, linked=(), preload=True):
    d = M.MTLComputePipelineDescriptor.new()
    d.setComputeFunction_(l.newFunctionWithName_(kernel))
    fns = [l.newFunctionWithName_(n) for n in linked]
    if fns:
        lf = M.MTLLinkedFunctions.new(); lf.setFunctions_(fns); d.setLinkedFunctions_(lf)
    if preload:
        d.setPreloadedLibraries_([dyl])
    p, err = dev.newComputePipelineStateWithDescriptor_options_reflection_error_(d, 0, None, None)
    assert p is not None, err
    return p, fns
def run(p, table=None, change=None):
    cb = q.commandBuffer(); enc = cb.computeCommandEncoder()
    enc.setComputePipelineState_(p)
    enc.setBuffer_offset_atIndex_(x, 0, 0); enc.setBuffer_offset_atIndex_(out, 0, 1)
    enc.setBytes_length_atIndex_(struct.pack("<I", OFF), 4, 2)
    if table is not None:
        enc.setVisibleFunctionTable_atBufferIndex_(table, 3)
    enc.dispatchThreads_threadsPerThreadgroup_(M.MTLSizeMake(64, 1, 1), M.MTLSizeMake(32, 1, 1))
    enc.endEncoding()
    if change:
        change()            # before the GPU runs it: the recorded entries are not what it calls
    cb.commit(); cb.waitUntilCompleted()
run(pso(lib, "vis_direct", ["rd"])[0])
run(pso(lib, "vis_dylib")[0])
run(pso(ulib, "vis_dylib", preload=False)[0])
run(pso(plib, "vis_pointer", ["twice", "inc"])[0])
p, fns = pso(plib, "vis_table", ["twice", "inc"])
vd = M.MTLVisibleFunctionTableDescriptor.new(); vd.setFunctionCount_(2)
t = p.newVisibleFunctionTableWithDescriptor_(vd)
hs = [p.functionHandleWithFunction_(f) for f in fns]
t.setFunctions_withRange_(hs, (0, 2))
run(p, t)
run(p, t, change=lambda: t.setFunction_atIndex_(hs[1], 0))
'''


@pytest.mark.gpu
def test_recorded_visible_calls(tmp_path):
    """The kernels, recorded: a visible function of the kernel's own library is joined, a call
    into a dynamic library made from source runs its recorded source, a call through the
    recorded table runs the recorded entry (all DEFINITE); a call through a function pointer
    stops the run (SUSPECT); a table changed after the launch was encoded is not analysed. A
    dynamic library loaded from its file is linked from the metallib inside it. Stage A
    rebuilds the dynamic libraries and the table. The
    dynamic library's kernel library was built with MTLCompileOptions.new(), whose recorded
    language version is 2.3."""
    from airlean.gpu.runner import run_on_gpu
    from airlean.record.recorder import record
    (tmp_path / "ptr.metal").write_text(PTR)
    ds = record([sys.executable, "-c", PROGRAM, str(K / "visible_calls.metal"),
                 str(tmp_path / "ptr.metal"), str(tmp_path / "ext.metallib")], tmp_path / "r.jsonl")
    assert [d.kernel for d in ds] == ["vis_direct", "vis_dylib", "vis_dylib", "vis_pointer", "vis_table",
                                      "vis_table"]
    ext = str(tmp_path / "ext.metallib")
    assert [lib["install_name"] for lib in ds[1].compile_options["libraries"]] == [ext]
    assert ds[1].compile_options["libraries"][0]["source"].startswith("int ext_add")
    assert ds[1].extra["preloaded_libraries"] == ds[1].compile_options["libraries"]
    assert ds[2].compile_options["libraries"][0]["library_origin"] == "newDynamicLibraryWithURL"
    assert ds[4].extra["function_tables"] == [{"index": 3, "size": 2, "entries": ["twice", "inc"]}]
    assert "function-table(unsupported)" not in ds[4].origin and "function_tables" not in ds[5].extra
    assert _run(ds[2]) == ([("oob-write", DEFINITE)], [])
    a = analyze_dispatches(ds[:2] + ds[3:], gpu=False, workers=1)
    assert sorted((f.kernel, f.kind, f.tier) for f in a.findings) == [
        ("vis_direct", "oob-read", DEFINITE), ("vis_dylib", "oob-write", DEFINITE),
        ("vis_pointer", "oob-write", DEFINITE), ("vis_table", "oob-write", DEFINITE)]
    why = dict(a.not_analysed)
    assert "vis_pointer" not in why and "function-table" in why["vis_table"]
    # stage A: the same launches with an offset in bounds, on the GPU
    for d, want in ((ds[1], [g + 1 for g in range(64)]), (ds[2], [g + 1 for g in range(64)]),
                    (ds[4], [g + 1 if g & 1 else 2 * g for g in range(64)])):
        d.bytes_args = [BytesBinding(2, struct.pack("<I", 0))]
        r = run_on_gpu(d, isolate=False)
        assert r.status == "ok", r.error
        assert list(struct.unpack("<64i", r.buffers_out[1])) == want
