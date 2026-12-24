"""Static AIR lint: atomic<float> compare-exchange loops decided by a float comparison (BUGS.md N11).

Lean finds them (verdictcheck `lint`, lean/AIRLean/Verdict/Lint.lean), pinned to frozen Lean
answers in tests/fixtures/lean_answers/air_lint.json."""
import json
from pathlib import Path

import pytest

from airlean.air import lint
from airlean.air.lint import barrier_leads, float_cas_compare
from airlean.dispatch import SUSPECT

FROZEN = json.loads((Path(__file__).parents[1] / "fixtures" / "lean_answers" / "air_lint.json").read_text())

# Lowering found in PyTorch 2.15.0's shipped metallib (scatter_amin_dense_float_long): the loop
# exits when `fcmp ueq` says the returned value equals the expected one.
BAD = """
define weak_odr void @scatter_amin_dense_float_long(float addrspace(1)* noundef %0) {
52:
  %66 = tail call float @air.atomic.global.load.f32(float addrspace(1)* nocapture %0, i32 0, i32 2, i1 true)
  br label %71
71:
  %72 = phi float [ %66, %52 ], [ %81, %71 ]
  store float %72, float* %10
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
  store float %v, float* %6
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
    assert f[0].details == {"source": "lint", "cmpxchg_line": 10, "predicate": "ueq",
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
    # An equality compare of the CAS result against an unrelated register when nothing linked
    # it to expected* must not emit a false DEFINITE finding (LBUG020).
    unlinked = BAD.replace("  store float %72, float* %10\n", "")
    assert _lean(unlinked, "scatter_amin_dense_float_long") == []


def test_only_modules_with_a_cmpxchg_are_asked(monkeypatch):
    """No question without `cmpxchg` in the text; one per module text; a module the Lean parser
    rejects gets no finding."""
    from airlean.lean import verdict
    asked = []
    monkeypatch.setattr(lint, "_ASKED", {})
    monkeypatch.setattr(verdict, "ask", lambda reqs: asked.append(reqs) or [{"error": "e"}])
    assert float_cas_compare(GOOD.replace("cmpxchg", "xchg"), "k") == [] and asked == []
    assert float_cas_compare(BAD, "k") == float_cas_compare(BAD, "k") == [] and len(asked) == 1


@pytest.mark.lean
def test_lean_finds_what_the_reference_scan_finds():
    """Pinned Lean findings on the texts above and random compare-exchange loops match frozen
    answers in tests/fixtures/lean_answers/air_lint.json."""
    from test_lean_verdict import lint_requests
    texts = [r["text"] for r in lint_requests()]
    hits = 0
    for t, want in zip(texts, FROZEN["cas"]):
        got = [[f.line, f.details["predicate"], f.details["cmpxchg_line"]] for f in float_cas_compare(t, "k")]
        assert got == want, t
        hits += bool(got)
    assert hits > 30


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


def _lean_leads(lls) -> dict:
    """Lean's barrier leads per (module, kernel) over `.ll` files `lls`."""
    lean = {}
    for ll in lls:
        try:
            got = barrier_leads(Path(ll).read_text())
        except ValueError:
            continue
        for k, fs in got.items():
            assert all(f.tier == SUSPECT and f.kind == "lint-lead" for f in fs)
            lean[(str(ll), k)] = sorted([f.line, f.details["barriers"]] for f in fs)
    return lean


@pytest.mark.lean
def test_barrier_leads_agree_with_the_python_rule():
    """Lean's barrier lint (verdictcheck `barrier-leads`) matches frozen answers in
    tests/fixtures/lean_answers/air_lint.json on every committed leandiff module."""
    import leandiff
    base = leandiff.corpus_dir()
    got = {}
    for ll in sorted(base.glob("*/*.ll")):
        rel = str(ll.relative_to(base))
        try:
            res = barrier_leads(ll.read_text())
        except ValueError:
            continue
        for fs in res.values():
            assert all(f.tier == SUSPECT and f.kind == "lint-lead" for f in fs)
        got[rel] = {k: sorted([f.line, f.details["barriers"]] for f in fs) for k, fs in sorted(res.items())}
    assert len(got) > 50 and got == FROZEN["barrier_leandiff"]


@pytest.mark.lean
@pytest.mark.toolchain
def test_barrier_divergence_leads():
    """A branch on the thread's position whose sides reach different barriers first (including
    an early exit before a barrier) is a SUSPECT lint-lead; a barrier before the branch and a
    uniform loop are not."""
    from airlean.air.compile import compile_metal
    kernels = Path(__file__).parents[1] / "kernels"
    lean = _lean_leads([compile_metal(kernels / "sem_cases.metal"), compile_metal(text=BARRIER_SRC)])
    # loop_trip: the loop's entry test and its latch both depend on lid
    assert {k: len(v) for (_f, k), v in lean.items() if v} == {
        "barrier_div_bug": 1,
        "early_exit": 1,
        "loop_trip": 2,
    }
