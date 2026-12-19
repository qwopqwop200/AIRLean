"""Advisory AIR patches (airlean/report/patch.py): on planted defects
(tests/airsmith.py) a barrier fixes the race and a guard the out-of-bounds access, each checked
again on stage B's engine (the Lean finder); a patch that does not make the finding go away
cleanly is not shown. The guard's element size is Lean's layout (`leaneval --layout`), pinned to
the interpreter's (`sem_ref.layout`, the reference) on the committed AIR."""
import struct

import airsmith
import pytest

from airlean.air.compile import compile_metal
from airlean.dispatch import BufferBinding, Dispatch
from airlean.lean.stageb import run_dispatch
from airlean.report.patch import gep_alloc_sizes, suggest

pytestmark = pytest.mark.toolchain


def _definite(src, d, tmp_path):
    ll = compile_metal(text=src, out_dir=tmp_path)
    fs = [f for f in run_dispatch(str(ll), d).findings if f.tier == "definite"]
    return ll, fs


@pytest.mark.parametrize("kind, patch, what", [
    ("race", "barrier", "insert threadgroup_barrier(mem_flags::mem_threadgroup) before AIR line"),
    ("oob-read", "guard", "skip the read (which then gives 0) when index"),
    ("oob-write", "guard", "skip the write when index")])
def test_planted_defect_gets_a_patch(kind, patch, what, tmp_path):
    pl = airsmith.plant(airsmith.generate(3, statements=3), kind)
    ll, fs = _definite(pl.bug.src, airsmith.dispatch(pl.bug), tmp_path)
    assert fs and all(f.kind == kind for f in fs)
    p = suggest(ll, airsmith.dispatch(pl.bug), fs[0])
    assert p.kind == patch and what in p.summary
    assert any(x.startswith("+ ") for x in p.diff)
    assert _definite(pl.twin.src, airsmith.dispatch(pl.twin), tmp_path)[1] == []


RACE = """#include <metal_stdlib>
using namespace metal;
kernel void r(device uint* out [[buffer(0)]], uint lid [[thread_position_in_threadgroup]]) {
    threadgroup uint t[64];
    if (lid < LIMITu) {
        t[lid] = lid;
        out[lid] = t[(lid + 32u) % LIMITu];
    }
}
"""


def _race(limit):
    return RACE.replace("LIMIT", str(limit)), Dispatch(
        kernel="r", dispatch_kind="threads", grid=(64, 1, 1), threads_per_threadgroup=(64, 1, 1),
        buffers=[BufferBinding(0, 256, buffer_id="o", data=bytes(256), data_valid=True)])


def test_barrier_declared_when_the_kernel_has_none(tmp_path):
    ll, fs = _definite(*_race(64), tmp_path)
    assert "air.wg.barrier" not in ll.read_text() and fs[0].kind == "race"
    assert suggest(ll, _race(64)[1], fs[0]).kind == "barrier"


def test_no_patch_when_the_barrier_would_diverge(tmp_path):
    """The race is inside `if (lid < 48)`: a barrier there is not reached by threads 48-63, so
    the patched kernel is not clean and nothing is shown."""
    ll, fs = _definite(*_race(48), tmp_path)
    assert fs and fs[0].kind == "race"
    assert suggest(ll, _race(48)[1], fs[0]) is None


def test_no_patch_for_other_kinds_or_a_finding_not_reported(tmp_path):
    pl = airsmith.plant(airsmith.generate(3, statements=3), "div-by-zero")
    d = airsmith.dispatch(pl.bug)
    ll, fs = _definite(pl.bug.src, d, tmp_path)
    assert fs[0].kind == "div-by-zero" and suggest(ll, d, fs[0]) is None
    pl = airsmith.plant(airsmith.generate(3, statements=3), "oob-read")
    d = airsmith.dispatch(pl.bug)
    ll, fs = _definite(pl.bug.src, d, tmp_path)
    fs[0].line += 1                     # the original run does not report this one
    assert suggest(ll, d, fs[0]) is None


def test_guard_in_a_branch_renames_the_phi_predecessor(tmp_path):
    src = """#include <metal_stdlib>
using namespace metal;
kernel void p(device float* out [[buffer(0)]], const device float* in [[buffer(1)]],
              uint i [[thread_position_in_grid]]) {
    float v = 1.0f;
    if (in[i] > 0.5f)
        v = in[i + 1];
    out[i] = v;
}
"""
    d = Dispatch(kernel="p", dispatch_kind="threads", grid=(4, 1, 1), threads_per_threadgroup=(4, 1, 1),
                 buffers=[BufferBinding(0, 16, buffer_id="o", data=bytes(16), data_valid=True),
                          BufferBinding(1, 16, buffer_id="i", data=struct.pack("<4f", 1, 2, 3, 4),
                                        data_valid=True)])
    ll, fs = _definite(src, d, tmp_path)
    p = suggest(ll, d, fs[0])
    assert p.kind == "guard" and "is not below 4, the element count of in [[buffer(1)]]" in p.summary
    old, new = p.diff[-2:]                  # the phi after the branch: its predecessor is the join
    assert old.startswith("- ") and " phi float " in old and ", %airlean.report.patch.join ]" in new


def test_gep_sizes_are_the_interpreters():
    """Lean's allocation size of every GEP's source element type in the committed AIR (the
    leandiff cases) equals the interpreter layout's; a line without a GEP gives None."""

    import leandiff
    from air_ref.ast import Unsupported
    from air_ref.parse import parse_module
    from sem_ref.layout import Layout
    n = 0
    for ll in sorted(leandiff.corpus_dir().glob("*/kernel.ll")):
        try:
            mod = parse_module(ll.read_text(), str(ll))
        except Unsupported:
            continue
        geps = [i for fn in mod.functions.values() for b in fn.blocks for i in b.instrs
                if i.op == "getelementptr"]
        if not geps:
            continue
        lines = [i.line for i in geps] + [1]
        want = [Layout(mod).alloc_size(i.extra["src_ty"]) for i in geps] + [None]
        assert gep_alloc_sizes(ll, lines) == want, ll
        n += len(geps)
    assert n > 100


def _accept_ref(base, res, before, after, gone) -> bool:
    """The Python rule `patch.suggest` ran before Lean decided it (verdictcheck `patch-accept`)."""
    complete = (res.unsupported is None and set(base.threadgroups_run) <= set(res.threadgroups_run)
                and all(n in base.notes or n.startswith("adaptive sampling") for n in res.notes))
    return gone[0] in before and complete and not after & set(gone) and after <= before


@pytest.mark.lean
def test_patch_acceptance_is_the_python_rule():
    """Lean's acceptance of a patched run (lean/AIRLean/Verdict/PatchAccept.lean) equals the
    Python rule it replaced on random runs, findings and notes."""
    import random
    from types import SimpleNamespace

    from airlean.report.patch import accept
    rng = random.Random(5)
    kinds, lines = ["race", "oob-read", "uninit-read"], [3, 7, 9, None]
    notes = ["adaptive sampling: 4 of 16", "dispatch stopped: limit", "n1", "n2"]
    seen = [0, 0]
    for t in range(300):
        def run(unsup=False):
            return SimpleNamespace(
                unsupported="x" if unsup and rng.random() < 0.15 else None,
                threadgroups_run=[(i, 0, 0) for i in range(4) if rng.random() < 0.8],
                notes=[n for n in notes if rng.random() < 0.3])
        base, res = run(), run(True)
        if rng.random() < 0.5:
            res.threadgroups_run = list(base.threadgroups_run) + [(9, 0, 0)]
        def fs():
            return {(rng.choice(kinds), rng.choice(lines)) for _ in range(rng.randint(0, 3))}
        before, after = fs(), fs()
        f = (rng.choice(kinds), rng.choice(lines[:3]))
        if rng.random() < 0.7:
            before.add(f)
        if rng.random() < 0.5:
            after -= {f}
            after &= before
        gone = [f, (f[0], rng.choice(lines))]
        want = _accept_ref(base, res, before, after, gone)
        assert accept(base, res, before, after, gone) == want, t
        seen[want] += 1
    assert min(seen) > 20, seen
