"""Static AIR lint: atomic<float> compare-exchange loops decided by a float comparison (BUGS.md N11).

Lean finds them (verdictcheck `lint`, lean/AIRLean/Verdict/Lint.lean); the former Python scan
(tests/lint_ref.py) is the differential test's reference."""
from pathlib import Path

import pytest

import lint_ref
from airlean import paths
from airlean.air import lint
from airlean.air.lint import float_cas_compare
from airlean.dispatch import SUSPECT

# Lowering found in PyTorch 2.15.0's shipped metallib (scatter_amin_dense_float_long): the loop
# exits when `fcmp ueq` says the returned value equals the expected one.
BAD = """
define weak_odr void @scatter_amin_dense_float_long(float addrspace(1)* noundef %0) {
52:
  %66 = tail call float @air.atomic.global.load.f32(float addrspace(1)* nocapture %0, i32 0, i32 2, i1 true)
  br label %71
71:
  %72 = phi float [ %66, %52 ], [ %81, %71 ]
  %78 = tail call float @air.fmin.f32(float %72, float -1.0)
  %81 = call float @air.atomic.global.cmpxchg.weak.f32(float addrspace(1)* nocapture %0, float* nocapture nonnull %10, float %78, i32 0, i32 0, i32 2, i1 true)
  %82 = fcmp ueq float %72, %81
  br i1 %82, label %84, label %71
84:
  ret void
}
"""

# What the current offline compiler emits for the same source: a bitwise test.
GOOD = """
define void @cas_float(float addrspace(1)* %0) {
  %14 = call fast float @air.atomic.global.cmpxchg.weak.f32(float addrspace(1)* nocapture %0, float* nocapture nonnull %6, float %11, i32 0, i32 0, i32 2, i32 0, i1 true)
  %15 = bitcast float %9 to i32
  %16 = bitcast float %14 to i32
  %17 = icmp eq i32 %15, %16
  br i1 %17, label %a, label %b
a:
  ret void
b:
  ret void
}
"""

# A float compare of the CAS result that does not decide a branch (e.g. a later min) is not the bug.
NOBRANCH = """
define void @k(float addrspace(1)* %0) {
  %14 = call float @air.atomic.global.cmpxchg.weak.f32(float addrspace(1)* %0, float* %6, float %11, i32 0, i32 0, i32 2, i1 true)
  %15 = fcmp olt float %14, 1.0
  %16 = select i1 %15, float %14, float 1.0
  ret void
}
"""


# The loop's own ordering test on the returned value (`while (val < old)`) is not the success
# test of the exchange: only an equality compare can decide that.
ORDERING = """
define void @k(float addrspace(1)* %0, float %v) {
b:
  %14 = call float @air.atomic.global.cmpxchg.weak.f32(float addrspace(1)* %0, float* %6, float %v, i32 0, i32 0, i32 2, i1 true)
  %15 = fcmp fast olt float %v, %14
  br i1 %15, label %b, label %c
c:
  ret void
}
"""


def _lean(text, kernel="k"):
    return float_cas_compare(text, kernel)


@pytest.mark.lean
def test_ordering_compare_of_cas_result_is_clean():
    assert _lean(ORDERING) == []
    une = ORDERING.replace("fcmp fast olt float %v, %14", "fcmp une float %14, %v")
    assert [f.details["predicate"] for f in _lean(une)] == ["une"]


@pytest.mark.lean
def test_float_compare_deciding_cas_loop_is_definite():
    f = _lean(BAD, "scatter_amin_dense_float_long")
    assert len(f) == 1
    assert f[0].kind == "float-cas-compare" and f[0].tier == "definite"
    assert f[0].details == {"source": "lint", "cmpxchg_line": 9, "predicate": "ueq",
                            "lean": "verified: verdictcheck lint"}
    assert f[0].line == BAD.split("\n").index("  %82 = fcmp ueq float %72, %81") + 1
    assert "(in " not in f[0].message and "(in scatter_amin" in _lean(BAD, "other")[0].message


@pytest.mark.lean
def test_metadata_attachments_do_not_hide_the_compare():
    """A debug build attaches `!dbg` to every instruction: the compare still decides the loop."""
    dbg = BAD.replace("%72, %81\n", "%72, %81, !dbg !12\n").replace("i1 true)\n", "i1 true), !dbg !11\n")
    assert ", !dbg !12" in dbg
    assert [(f.line, f.details["predicate"]) for f in _lean(dbg)] == \
        [(f.line, f.details["predicate"]) for f in _lean(BAD)]


@pytest.mark.lean
def test_bitwise_cas_and_unrelated_compares_are_clean():
    assert _lean(GOOD, "cas_float") == []
    assert _lean(NOBRANCH) == []


def test_only_modules_with_a_cmpxchg_are_asked(monkeypatch):
    """No question without `cmpxchg` in the text; one per module text; a module the Lean parser
    rejects gets no finding."""
    from airlean import verdict
    asked = []
    monkeypatch.setattr(lint, "_ASKED", {})
    monkeypatch.setattr(verdict, "ask", lambda reqs: asked.append(reqs) or [{"error": "e"}])
    assert float_cas_compare(GOOD.replace("cmpxchg", "xchg"), "k") == [] and asked == []
    assert float_cas_compare(BAD, "k") == float_cas_compare(BAD, "k") == [] and len(asked) == 1


@pytest.mark.lean
def test_lean_finds_what_the_reference_scan_finds():
    """Differential test: Lean's findings equal the former Python scan's (tests/lint_ref.py) on
    the texts above and the random compare-exchange loops of tests/test_lean_verdict.py."""
    from test_lean_verdict import lint_requests
    texts = [r["text"] for r in lint_requests()]
    hits = 0
    for t in texts:
        got = [(f.line, f.details["predicate"], f.details["cmpxchg_line"]) for f in float_cas_compare(t, "k")]
        want = [(line, pred, cl) for _fn, line, pred, cl in lint_ref.cas_compares(t)]
        assert got == want, t
        hits += bool(got)
    assert hits > 40


BARRIER_SRC = """#include <metal_stdlib>
using namespace metal;
kernel void early_exit(device float* out [[buffer(0)]], constant uint& n [[buffer(1)]],
                       uint lid [[thread_position_in_threadgroup]]) {
    threadgroup float buf[64];
    if (lid >= n) return;                   // exited threads do not block the barrier
    buf[lid] = float(lid);
    threadgroup_barrier(mem_flags::mem_threadgroup);
    out[lid] = buf[63 - lid];
}
kernel void loop_trip(device float* out [[buffer(0)]], uint lid [[thread_position_in_threadgroup]]) {
    threadgroup float buf[64];
    float acc = 0;
    for (uint k = 0; k < lid; ++k) {        // thread-dependent trip count around a barrier
        buf[lid] = acc;
        threadgroup_barrier(mem_flags::mem_threadgroup);
        acc += buf[63 - lid];
    }
    threadgroup_barrier(mem_flags::mem_threadgroup);
    out[lid] = acc;
}
kernel void uniform_loop(device float* out [[buffer(0)]], constant uint& n [[buffer(1)]],
                         uint lid [[thread_position_in_threadgroup]]) {
    threadgroup float buf[64];
    float acc = 0;
    for (uint k = 0; k < n; ++k) {
        buf[lid] = acc;
        threadgroup_barrier(mem_flags::mem_threadgroup);
        acc += buf[63 - lid];
        threadgroup_barrier(mem_flags::mem_threadgroup);
    }
    out[lid] = acc;
}
"""


def _lean_and_ref(lls) -> tuple:
    """(Lean's leads, the Python reference's) per (module, kernel) over the .ll files `lls`; a
    module the Lean parser rejects, or a kernel the Python parser rejects, is left out."""
    from air_lint_ref import leads as ref_leads

    from airlean.air.lint import barrier_leads
    from air_ref.parse import load_kernel
    lean, ref = {}, {}
    for ll in lls:
        try:
            got = barrier_leads(Path(ll).read_text())
        except ValueError:
            continue
        for k, fs in got.items():
            try:
                want = ref_leads(load_kernel(str(ll), k), k)
            except Exception:  # noqa: BLE001 - the reference cannot read it
                continue
            assert all(f.tier == SUSPECT and f.kind == "lint-lead" for f in fs)
            lean[(str(ll), k)] = sorted((f.line, f.details["barriers"]) for f in fs)
            ref[(str(ll), k)] = sorted(want)
    return lean, ref


@pytest.mark.lean
def test_barrier_leads_agree_with_the_python_rule():
    """Differential: Lean's barrier lint (verdictcheck `barrier-leads`) and the Python rule it
    replaced (tests/air_lint_ref.py) give the same leads on every kernel of the committed leandiff
    modules."""
    lls = sorted((Path(__file__).parent / "data" / "leandiff").glob("*/*.ll"))
    lean, ref = _lean_and_ref(lls)
    assert len(lean) > 50 and lean == ref


@pytest.mark.lean
@pytest.mark.corpus(paths.cache("metallib_ll"), paths.cache("jit"))
def test_barrier_leads_agree_on_cached_air():
    """The same on every 10th cached module up to 4 MB (shipped metallibs and recorded sources)."""
    lls = []
    for d in (paths.cache("metallib_ll"), paths.cache("jit"), paths.mlx_air_dir("head")):
        files = sorted(d.glob("*.ll")) if d.is_dir() else []
        lls += [f for f in files[::10] if f.stat().st_size <= 4 * 2 ** 20]
    lean, ref = _lean_and_ref(lls)
    assert len(lean) > 100 and lean == ref


@pytest.mark.lean
@pytest.mark.toolchain
def test_barrier_divergence_leads():
    """A branch on the thread's position whose sides reach different barriers
    first is a SUSPECT lint-lead; an early return before the barrier (MLX col_reduce_small), a
    barrier before the branch and a uniform loop are not. Lean and the Python rule agree on every
    kernel of tests/kernels."""
    from airlean.air.compile import compile_metal
    from conftest import compile_test_kernel
    kernels = Path(__file__).parent / "kernels"
    lean, ref = _lean_and_ref([compile_metal(kernels / "sem_cases.metal"), compile_metal(text=BARRIER_SRC)])
    # loop_trip: the loop's entry test and its latch both depend on lid
    assert {k: len(v) for (_f, k), v in lean.items() if v} == {"barrier_div_bug": 1, "loop_trip": 2}
    assert lean == ref
    lean, ref = _lean_and_ref([compile_test_kernel(f) for f in sorted(kernels.glob("*.metal"))])
    assert lean == ref
