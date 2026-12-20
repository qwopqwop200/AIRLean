"""The Lean AIR parser (lean/AIRLean/IR/Parse.lean) against air_ref.parse.

`lake exe airlean-test airparse` reads .ll paths on stdin and prints each module's canonical text
(lean/AIRLean/IR/Dump.lean); tests/air_dump.py writes the same text for parse_module's Module.
Every module must give the same text in both, or be rejected by both. Sources: a module with
every construct the parser covers, malformed modules, the test-suite kernels (tests/kernels),
and the AIR in the local cache (recorded sources, disassembled metallibs, the MLX AIR corpus).
`airparse --roundtrip` prints each module back to .ll (lean/AIRLean/IR/Print.lean) and parses it
again: the same module up to line numbers. `airparse --json` compares the Lean parse with the
module the Python parse gives through JSON (tests/air_ref/tojson.py, read by
lean/AIRLean/IR/FromJson.lean), the data overflowcheck read before it parsed .ll itself: they must
be equal (lean/AIRLean/IR/ParseJson.lean), or both parsers reject the file.
"""
from __future__ import annotations

import contextlib
import subprocess
import tempfile
import threading
from pathlib import Path

import pytest
from air_dump import dump
from air_ref import tojson
from air_ref.ast import Unsupported
from air_ref.parse import parse_module
from conftest import lean_bin

from airlean import paths

KERNELS = Path(__file__).resolve().parents[1] / "kernels"


@pytest.fixture(scope="module")
def airparse() -> Path:
    return lean_bin("airparse") / "airparse"


def _python(path) -> list | None:
    """parse_module's canonical text, None when it rejects the module (any other exception is a
    parser bug and fails the test)."""
    try:
        return list(dump(parse_module(Path(path).read_text(), str(path))))
    except Unsupported:
        return None


def compare(exe: Path, files) -> tuple[dict, list]:
    """Run both parsers on `files`: (counts, disagreements). One airparse process reads all
    paths; its output is read module by module, so memory stays bounded by one module."""
    files = [str(f) for f in files]
    p = subprocess.Popen([str(exe)], stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True)

    def feed():
        with contextlib.suppress(BrokenPipeError, OSError):
            p.stdin.write("".join(f + "\n" for f in files))
        with contextlib.suppress(OSError, ValueError):
            p.stdin.close()
    threading.Thread(target=feed, daemon=True).start()
    n = {"files": 0, "rejected": 0, "functions": 0, "instructions": 0}
    bad = []
    try:
        for f in files:
            assert p.stdout.readline() == f"== {f}\n"
            lean = []
            for line in iter(p.stdout.readline, "== end\n"):
                assert line, f"airparse stopped in {f}"
                lean.append(line[:-1])
            py = _python(f)
            n["files"] += 1
            if len(lean) == 1 and lean[0].startswith("error "):
                n["rejected"] += py is None
                if py is not None:
                    bad.append((f, "only Lean rejects: " + lean[0]))
            elif py is None:
                bad.append((f, "only Python rejects"))
            elif py != lean:
                k = next((k for k, (a, b) in enumerate(zip(py, lean)) if a != b), min(len(py), len(lean)))
                bad.append((f, f"line {k}: python {py[k:k + 1]} lean {lean[k:k + 1]}"))
            else:
                n["functions"] += sum(1 for s in py if s.startswith(("define ", "declare ")))
                n["instructions"] += sum(1 for s in py if s.startswith("    "))
        assert p.wait(timeout=60) == 0
    finally:
        if p.poll() is None:
            with contextlib.suppress(OSError):
                p.kill()
            with contextlib.suppress(OSError):
                p.wait(timeout=10)
        for pipe in (p.stdout, p.stdin):
            if pipe is not None:
                with contextlib.suppress(OSError, ValueError):
                    pipe.close()
    return n, bad


def json_failures(exe: Path, files) -> tuple[int, list]:
    """(modules compared, disagreements) of the Lean parse and the Python parse through JSON;
    one file at a time, so memory stays bounded by one module."""
    p = subprocess.Popen([str(exe), "--json"], stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                         text=True)
    n, bad = 0, []
    try:
        with tempfile.TemporaryDirectory(prefix="airlean-parsejson-") as tmp:
            js = Path(tmp) / "m.json"
            for f in map(str, files):
                try:
                    js.write_text(tojson.dumps(parse_module(Path(f).read_text(), f)))
                    py = True
                except Unsupported:
                    py = False
                p.stdin.write(f"{f}\t{js}\n")
                p.stdin.flush()
                ans = p.stdout.readline()[len(f) + 1:-1]
                if ans.startswith("error ") and not py:
                    continue
                n += 1
                if ans != "same" or not py:
                    bad.append((f, ans if py else "only Python rejects"))
        p.stdin.close()
        assert p.wait(timeout=60) == 0
    finally:
        if p.poll() is None:
            with contextlib.suppress(OSError):
                p.kill()
            with contextlib.suppress(OSError):
                p.wait(timeout=10)
        for pipe in (p.stdout, p.stdin):
            if pipe is not None:
                with contextlib.suppress(OSError, ValueError):
                    pipe.close()
    return n, bad


def roundtrip_failures(exe: Path, files) -> list:
    r = subprocess.run([str(exe), "--roundtrip"], input="".join(f"{f}\n" for f in files),
                       capture_output=True, text=True, timeout=1800)
    assert r.returncode == 0, r.stderr[-2000:]
    status = r.stdout.splitlines()[1::3]
    assert len(status) == len(files), r.stdout[-2000:]
    return [(str(f), s) for f, s in zip(files, status) if s != "roundtrip ok"]


EDGE = r'''; ModuleID = 'edge.metal'
source_filename = "edge.metal"
target datalayout = "e-p:64:64:64-i1:8:8"
target triple = "air64_v26-apple-macosx14.0.0"

%struct.node = type { i32, %struct.node addrspace(1)* }
%struct.packed = type <{ i8, i32 }>
%struct.opq = type opaque
%"struct.q name" = type { float }
$cd = comdat any

@g.f = internal addrspace(2) constant [4 x half] [half 0xH3C00, half 1.0, half -2.5, half 0xH7E00], align 2
@g.s = private unnamed_addr constant [6 x i8] c"ab\5C\\\00\FF", section "air.str"
@g.z = addrspace(3) global [16 x float] undef, align 4
@g.e = external global i32
@g.ei = linkonce_odr addrspace(2) externally_initialized constant i32 undef, section "air.fc", align 4
@g.ce = constant float addrspace(3)* getelementptr inbounds ([16 x float], [16 x float] addrspace(3)* @g.z, i64 0, i64 1)
@g.cmp = constant i1 icmp eq (i32 ptrtoint (i32* @g.e to i32), i32 0)
@g.sel = constant i32 select (i1 true, i32 1, i32 2)
@g.bin = constant i64 add nsw (i64 ptrtoint (i32* @g.e to i64), i64 8)
@g.d = constant double 0x3FB999999999999A
@g.bf = constant bfloat 0xR3F80
@g.fl = constant <3 x float> <float 1.000000e+00, float 0x36A0000000000000, float 1.401298464324817e-45>
@g.st = constant { i32, %struct.packed } { i32 -1, %struct.packed <{ i8 s0xFF, i32 u0x10 }> }
@g.nul = constant i32* null
@g.zi = constant %"struct.q name" zeroinitializer
@g.ps = constant <2 x i32> poison
@fc0 = internal constant i1 true
@"g quoted\22" = global i32 0
@llvm.global_ctors = appending global [1 x { i32, void ()*, i8* }] [{ i32, void ()*, i8* } { i32 65535, void ()* bitcast (void ()* @init2 to void ()*), i8* null }]

declare float @llvm.fma.f32(float, float, float) #1
declare void @printf(i8*, ...)
declare void @llvm.dbg.value(metadata, metadata, metadata)

define internal void @init() section "air.static_init" {
  ret void
}

define internal void @init2() comdat($cd) {
  ret void
}

define void @k(float addrspace(1)* noalias nocapture "air-buffer-no-alias" %out, i32 %n, <3 x i32> %tid, %struct.node* %nd) local_unnamed_addr #0 !dbg !20 {
entry:
  %a = alloca [4 x i32], align 4
  %b = alloca i32, i32 2, align 8
  %x = extractelement <3 x i32> %tid, i64 0
  %c = icmp ult i32 %x, %n
  br i1 %c, label %body, label %"exit q"

body:                                             ; preds = %entry
  %p = getelementptr inbounds float, float addrspace(1)* %out, i32 %x
  %v = load volatile float, float addrspace(1)* %p, align 4, !tbaa !5
  %f = fadd fast float %v, 1.500000e+00
  %g = fneg nnan float %f
  %h = call nsz float @llvm.fma.f32(float %g, float 0x3FF0000000000000, float -0.000000e+00) #2
  %i = tail call fast float bitcast (float (float, float, float)* @llvm.fma.f32 to float (float, float, float)*)(float %h, float %h, float %h)
  store float %i, float addrspace(1)* %p, align 4, !tbaa !5
  %vv = insertelement <2 x float> undef, float %i, i32 0
  %sh = shufflevector <2 x float> %vv, <2 x float> poison, <4 x i32> <i32 0, i32 undef, i32 1, i32 0>
  %sz = shufflevector <2 x float> %vv, <2 x float> undef, <2 x i32> zeroinitializer
  %ag = insertvalue { i32, float } undef, i32 7, 0
  %ev = extractvalue { i32, float } %ag, 1
  %fp = getelementptr %struct.node, %struct.node* %nd, i64 0, i32 1
  %pp = load %struct.node addrspace(1)*, %struct.node addrspace(1)** %fp, align 8
  %rmw = atomicrmw volatile add i32* %b, i32 1 seq_cst, align 4
  %cx = cmpxchg weak i32* %b, i32 0, i32 1 acq_rel monotonic, align 4
  fence release
  %sel = select fast i1 %c, float %f, float %ev
  %fc = fcmp nnan oeq float %sel, 0x7FF8000000000000
  %z = zext i1 %fc to i32
  %sx = sext i32 %z to i64
  %sw = trunc i64 %sx to i8
  %fr = freeze i8 %sw
  call void @llvm.dbg.value(metadata float %f, metadata !21, metadata !DIExpression()), !dbg !22
  call void (i8*, ...) @printf(i8* getelementptr inbounds ([6 x i8], [6 x i8]* @g.s, i64 0, i64 0), i32 %z)
  switch i32 %z, label %"exit q" [
    i32 0, label %loop
    i32 -1, label %body
  ], !dbg !22

loop:
  %ph = phi i32 [ 0, %body ], [ %nx, %loop ]
  %nx = add nuw nsw i32 %ph, 1
  %sd = sdiv exact i32 %nx, 2
  %cmp2 = icmp slt i32 %sd, %n
  br i1 %cmp2, label %loop, label %"exit q", !llvm.loop !23

"exit q":
  ret void
}

define i32 @numbered(i32 %0, i32) {
  %3 = add i32 %0, %1
  ret i32 %3
}

attributes #0 = { convergent mustprogress "frame-pointer"="all" }
attributes #1 = { nounwind readnone }
attributes #2 = { nounwind }

!llvm.module.flags = !{!0}
!air.kernel = !{!1}
!air.compile_options = !{!10, !11}
!air.function_constants = !{!12}
!air.version = !{!13}
!0 = !{i32 7, !"air.max_device_buffers", i32 31}
!1 = !{void (float addrspace(1)*, i32, <3 x i32>, %struct.node*)* @k, !2, !3, !9}
!2 = !{}
!3 = !{!4, !6, !7, !8}
!4 = !{i32 0, !"air.buffer", !"air.location_index", i32 0, i32 1, !"air.read_write", !"air.address_space", i32 1, !"air.arg_type_size", i32 4, !"air.arg_type_align_size", i32 4, !"air.arg_type_name", !"float", !"air.arg_name", !"out"}
!5 = !{!14, !14, i64 0}
!6 = !{i32 1, !"air.buffer", !"air.function_constant", !12, !"air.location_index", i32 1, i32 1, !"air.read", !"air.address_space", i32 3, !"air.arg_type_name", !"int", !"air.arg_name", !"n"}
!7 = !{i32 2, !"air.thread_position_in_grid", !"air.arg_type_name", !"uint3", !"air.arg_name", !"tid"}
!8 = !{i32 7, !"air.arg_unused"}
!9 = !{!"air.max_work_group_size", i32 256}
!10 = !{!"air.compile.fast_math_enable"}
!11 = !{!"air.compile.framebuffer_fetch_enable"}
!12 = !{i1* @fc0, !"bool", !"use_fc", i32 3}
!13 = !{i32 2, i32 6, i32 0}
!14 = !{!"omnipotent char", !15, i64 0}
!15 = !{!"Simple C++ TBAA"}
!20 = distinct !DISubprogram(name: "k", scope: null)
!21 = !DILocalVariable(name: "f", scope: !20)
!22 = !DILocation(line: 3, column: 5, scope: !20)
!23 = distinct !{!23, !24}
!24 = !{!"llvm.loop.mustprogress"}
'''

# Each must be rejected by both parsers.
MALFORMED = [
    ("%3 = load i32, i32* null", "%3 = load ptr, ptr null"),
    ("ret void\n}", "call void asm \"nop\", \"\"()\n  ret void\n}"),
    ("ret void\n}", "call void undef()\n  ret void\n}"),
    ("%3 = load i32, i32* null", "%3 = load atomic i32, i32* null seq_cst, align 4"),
    ("%3 = load i32, i32* null", "%3 = fadd float 0x3FF0000000000000, 0.1"),
    ("%3 = load i32, i32* null", "%3 = fadd half 0xH3C00, 0xR3F80"),
    ("%3 = load i32, i32* null", "%3 = add i0 1, 1"),
    ("%3 = load i32, i32* null", "%3 = getelementptr %struct.nope, %struct.nope* null, i64 0, i32 1"),
    ("%3 = load i32, i32* null", "%3 = getelementptr { i32 }, { i32 }* null, i64 0, i32 %0"),
    ("%3 = load i32, i32* null", "%3 = load i32, i32* null, align 4 junk"),
    ("ret void\n}", "call void @f() [ \"x\"(i32 0) ]\n  ret void\n}"),
    ("ret void\n}", "br label %4\n4:\n  %5 = add i32 1, 1\n}"),
    ("ret void\n}", "ret void\n"),
    ("define void @f(i32 %0)", "define void @f(i32 %0, ...)"),
    ("!0 = !{i32 1}", "!0 = !{!\"air.max_work_group_size\", !\"x\"}\n!air.kernel = !{!1}\n"
     "!1 = !{void (i32)* @f, !2, !2, !0}\n!2 = !{}"),
    ("!0 = !{i32 1}", "!air.kernel = !{!7}"),
    ("!0 = !{i32 1}", "module asm \"nop\""),
    ("!0 = !{i32 1}", "@a = alias i32, i32* @b"),
    ("define void @f(i32 %0)", "define void @f(i32 %0) addrspace 1"),
    ("!0 = !{i32 1}", '@s = constant [3 x i8] c"a\\zz"'),
    ("!0 = !{i32 1}", '@s = constant [1 x i8] c"\\4"'),
]
BASE = '''target triple = "air64-apple-macosx14.0.0"
define void @f(i32 %0) {
  %3 = load i32, i32* null
  ret void
}
!0 = !{i32 1}
'''


@pytest.mark.lean
def test_edge_and_malformed_modules_agree(airparse, tmp_path):
    files = [tmp_path / "edge.ll"]
    files[0].write_text(EDGE)
    for k, (old, new) in enumerate(MALFORMED):
        assert old in BASE
        files.append(tmp_path / f"bad{k}.ll")
        files[-1].write_text(BASE.replace(old, new, 1))
    n, bad = compare(airparse, files)
    assert not bad, bad
    assert n["rejected"] == len(MALFORMED) and n["instructions"] == 41, n
    assert roundtrip_failures(airparse, files[:1]) == []
    assert json_failures(airparse, files) == (1, [])


@pytest.mark.lean
def test_an_indirect_call_parses_alike(airparse, tmp_path):
    """An indirect call is a call of the reserved callee with the pointer first, in both parsers:
    a module with one is no longer rejected."""
    f = tmp_path / "ind.ll"
    f.write_text(BASE.replace("%3 = load i32, i32* null",
                              "%3 = inttoptr i32 %0 to i32 (i32)*\n  %4 = tail call i32 %3(i32 noundef %0)"))
    n, bad = compare(airparse, [f])
    assert not bad and n["rejected"] == 0, (n, bad)
    assert roundtrip_failures(airparse, [f]) == []
    assert json_failures(airparse, [f]) == (1, [])


@pytest.mark.lean
def test_syncscope_is_rejected_by_lean_only(airparse, tmp_path):
    """A documented model choice: Python keeps an atomic's syncscope in extra['scope'] and nothing
    reads it; the Lean AST has no place for it, so the Lean parser fails closed."""
    f = tmp_path / "s.ll"
    f.write_text(BASE.replace("%3 = load i32, i32* null", "fence syncscope(\"agent\") seq_cst"))
    n, bad = compare(airparse, [f])
    assert [b[1].split(":")[0] for b in bad] == ["only Lean rejects"], bad


@pytest.mark.lean
@pytest.mark.toolchain
def test_suite_kernels_agree(airparse, tmp_path):
    from conftest import compile_test_kernel
    files = [compile_test_kernel(k, out_dir=tmp_path) for k in sorted(KERNELS.glob("*.metal"))]
    n, bad = compare(airparse, files)
    assert not bad, bad
    assert n["files"] == len(files) > 10 and n["rejected"] == 0, n
    assert json_failures(airparse, files) == (len(files), [])


@pytest.mark.lean
def test_regress_fixtures_agree(airparse):
    """The AIR of the Lean replay's regression cases (tests/data/leandiff.tar.gz)."""
    import leandiff
    files = sorted(leandiff.corpus_dir().glob("*/*.ll"))
    n, bad = compare(airparse, files)
    assert not bad, bad
    assert n["files"] == len(files) > 50 and n["rejected"] == 0, n
    assert json_failures(airparse, files) == (len(files), [])


def _cached(step: int, max_mb: float) -> list:
    out = []
    for d in (paths.cache("compile"), paths.cache("jit"), paths.cache("metallib_ll"),
              paths.mlx_air_dir("head")):
        files = sorted(d.glob("*.ll")) if d.is_dir() else []
        out += [f for f in files[::step] if f.stat().st_size <= max_mb * 2 ** 20]
    return out


@pytest.mark.lean
@pytest.mark.corpus(paths.cache("jit"), paths.cache("metallib_ll"))
def test_cached_air_sample_agrees(airparse):
    """Every 40th cached module up to 4 MB: AIR of recorded sources and metallibs (golden, gate
    and hunt launches) and of the MLX corpus."""
    files = _cached(40, 4)
    n, bad = compare(airparse, files)
    assert not bad, bad
    assert n["files"] > 100, n
    assert roundtrip_failures(airparse, files) == []
    assert json_failures(airparse, files) == (len(files), [])


@pytest.mark.lean
@pytest.mark.slow
@pytest.mark.corpus(paths.cache("jit"), paths.cache("metallib_ll"))
def test_all_cached_air_agrees(airparse):
    files = _cached(1, 30)
    n, bad = compare(airparse, files)
    assert not bad, bad[:20]
    assert roundtrip_failures(airparse, files) == []
    m, bad = json_failures(airparse, files)
    assert not bad and m == n["files"] - n["rejected"], bad[:20]
