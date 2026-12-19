"""Time and size controls of the analysis:
--sem-time-limit, --quick, --max-per-kernel, --threadgroups; the budget cut that keeps the
boundary threadgroups is tested on the regression fixtures (test_regression_known.py).
Stage B refuses buffers above its cap, and the time limit
covers setup."""
import gzip
import tracemalloc

import golden_cases as G
import numpy as np
import pytest
from air_ref import air_file
from sem_ref import SemOptions

from airlean import analyze, cli
from airlean.analyze import Options, per_kernel, selected
from airlean.dispatch import DEFINITE, SUSPECT, BufferBinding, Dispatch
from airlean.engine import pipeline


def _opts(*args):
    a = cli.build_parser().parse_args(["analyze", "r.jsonl", *args])
    return cli.pipeline_options(a)


@pytest.mark.parametrize("args, want", [
    ((), (60, 0, None)),
    (("--quick",), (10, 2, None)),
    (("--quick", "--sem-time-limit", "30", "--max-per-kernel", "0"), (30, 0, None)),
    (("--threadgroups", "auto", "--max-per-kernel", "3"), (60, 3, "auto")),
])
def test_command_line(args, want):
    o = _opts(*args)
    assert (o.sem_time_limit, o.max_per_kernel, o.threadgroups) == want


def _launch(seq, n, kernel="k"):
    return Dispatch(kernel=kernel, grid=(n, 1, 1), threads_per_threadgroup=(1, 1, 1), seq=seq)


def test_max_per_kernel_keeps_first_last_and_spread():
    ds = [_launch(i, n) for i, n in enumerate((1, 2, 3, 4, 5, 1))] + [_launch(9, 7, "other")]
    # 5 signatures of k: the first, the middle and the last; seq 5 repeats the first signature
    assert [d.seq for d in per_kernel(ds, 3)] == [0, 2, 4, 5, 9]
    assert [d.seq for d in per_kernel(ds, 1)] == [0, 5, 9]
    assert per_kernel(ds, 10) == ds
    assert selected(ds, None, Options(max_per_kernel=1)) == {d.key() for d in per_kernel(ds, 1)}


@pytest.mark.parametrize("kernel, given, want", [
    ("custom_kernel_mine", None, "all"),       # your kernel (mx.fast.metal_kernel)
    ("affine_qmm", None, "auto"),
    ("custom_kernel_mine", "auto", "auto"),
    ("affine_qmm", "all", "all"),
])
def test_threadgroups_default_is_all_for_your_kernels(monkeypatch, kernel, given, want):
    seen = []

    def fake(d, index, **kw):
        seen.append(kw["tg_sample"])
        return pipeline.DispatchReport(dispatch=d, ll=None, how="test")
    monkeypatch.setattr(pipeline, "analyze_dispatch", fake)
    d = Dispatch(kernel=kernel, library_kind="source", source="//")
    analyze._sem_one((d, 60, None, given))
    assert seen == [want]


def _layer_norm(tmp_path):
    """The mlx4772 fixture launch (4 threadgroups) and an index that finds its AIR."""
    c = next(c for c in G.MANIFEST if c["id"] == "mlx4772_layer_norm")
    (d,) = G._dispatches(c["dispatch"])
    ll = tmp_path / "k.ll"
    ll.write_bytes(gzip.decompress((G.FX / c["buggy_ll"]).read_bytes()))
    return d, G._OneLL(ll)


def test_six_gib_binding_is_sparse(tmp_path):
    """A 6 GiB binding is sparse: only the pages the launch touches are filled,
    so it runs in seconds and little memory; touched pages count against the cap."""
    d, index = _layer_norm(tmp_path)
    b = d.buffer(0)
    b.length = b.alloc_length = 6 << 30
    tracemalloc.start()         # sees NumPy and bytes allocations, also lazily zeroed ones
    try:
        r = pipeline.analyze_dispatch(d, index, prefer_index=True, options=SemOptions(time_limit=60))
        assert tracemalloc.get_traced_memory()[1] < 1 << 27          # 9 MB here
    finally:
        tracemalloc.stop()
    assert r.unsupported is None and r.tgs == (4, 4)
    r = pipeline.analyze_dispatch(d, index, prefer_index=True, options=SemOptions(max_buffer_bytes=1 << 16))
    assert r.unsupported.startswith("buffer too large: the bound buffers and the touched pages")
    assert analyze.coverage([d], [r]).not_analysed == {"buffer too large": 1}
    # the cap is an option of the interpreter and counts every dense bound buffer (320 bytes here)
    d, index = _layer_norm(tmp_path)
    for cap, refused in ((319, True), (320, False)):
        r = pipeline.analyze_dispatch(d, index, prefer_index=True, options=SemOptions(max_buffer_bytes=cap))
        assert (r.unsupported or "").startswith("buffer too large") == refused


def test_time_limit_covers_setup(tmp_path):
    """A launch whose setup outlasts the time limit is cut there: no threadgroup ran, and it
    counts as cut by the time limit (stage C may check it), not as unsupported."""
    d, index = _layer_norm(tmp_path)
    d.buffer(0).data = None          # generated: setup fills it
    r = pipeline.analyze_dispatch(d, index, prefer_index=True, options=SemOptions(time_limit=1e-9))
    assert (r.unsupported, r.tgs, r.time_limited) == (None, (0, 4), True)
    assert analyze.coverage([d], [r]).time_limited == [(d.kernel, d.pid, d.seq, 0, 4)]


# The time limit inside a threadgroup (Machine._tick). The clock is replaced by a step count,
# so these tests do not depend on machine speed.
LOOP = """  %cnt = load i32, i32 addrspace(1)* %in, align 4
  br label %loop
loop:
  %i = phi i32 [ 0, %0 ], [ %n, %loop ]
  %n = add i32 %i, 1
  %c = icmp ult i32 %n, {bound}
  br i1 %c, label %loop, label %done
done:
"""
OOB = """  %q = add i32 %gid, 100
  %p = getelementptr inbounds i32, i32 addrspace(1)* %out, i32 %q
  store i32 1, i32 addrspace(1)* %p, align 4
"""


@pytest.fixture
def step_clock(monkeypatch):
    """Machine._over_time after `steps` interpreted instructions (of re-runs only when
    `reruns`), checked every 256."""
    from sem_ref import machine

    def set_(steps, reruns=False):
        monkeypatch.setattr(machine, "TIME_CHECK_STEPS", 256)
        monkeypatch.setattr(machine.Machine, "_over_time", lambda M: (
            (M.fill is not None or not reruns) and M.total_steps > steps))
    return set_


def _ir_run(body, gen, **kw):
    from sem_ref import run_dispatch as ref_run_dispatch
    from test_sem_ir import mod

    from airlean.dispatch import BufferBinding, Dispatch
    inp = False if gen else np.array([0] * 4, np.int32)
    bufs = [BufferBinding(0, 16, data=bytes(16), data_valid=True),
            BufferBinding(1, 16, data=None) if inp is False
            else BufferBinding(1, inp.nbytes, data=inp.tobytes(), data_valid=True)]
    d = Dispatch(kernel="k", dispatch_kind="threads", grid=(4, 1, 1),
                 threads_per_threadgroup=(4, 1, 1), buffers=bufs)
    r = ref_run_dispatch(mod(body + "  ret void"), d, options=SemOptions(time_limit=60), **kw)
    assert r.unsupported is None, r.unsupported
    return r


def test_time_limit_stops_inside_a_threadgroup(step_clock):
    """One threadgroup that would run 400 000 steps stops near the limit. It does not count as
    run, and the finding reported before the stop stands (no generated input to confirm)."""
    step_clock(5_000)
    r = _ir_run(OOB + LOOP.format(bound=100_000), gen=False)
    assert r.steps < 6_000
    assert (r.threadgroups_run, r.cut_threadgroup) == ([], (0, 0, 0))
    assert r.notes[-1].startswith("time limit reached inside threadgroup (0, 0, 0)")
    assert [(f.kind, f.tier) for f in r.findings] == [("oob-write", DEFINITE)]


def test_cut_threadgroup_finding_confirmed_by_the_fills(step_clock):
    """The run is cut in the threadgroup of a DEFINITE that read generated bytes: the re-runs
    cover that threadgroup and see the finding again before any cut, so it stays DEFINITE."""
    step_clock(5_000)
    r = _ir_run(OOB + LOOP.format(bound=100_000), gen=True)
    assert r.threadgroups_run == [] and r.cut_threadgroup == (0, 0, 0)
    [f] = r.findings
    assert f.tier == DEFINITE
    assert set(f.details["multi_fill"].values()) == {"same"}


def test_rerun_cut_by_the_time_limit_is_not_a_confirmation(step_clock):
    """The -1 and max fills make the loop before the fault long: their re-runs are cut before
    it. Not reached is not absent, but it does not confirm the DEFINITE either."""
    step_clock(5_000, reruns=True)
    r = _ir_run(LOOP.format(bound="%cnt") + OOB, gen=True)
    [f] = r.findings
    assert f.tier == SUSPECT
    assert f.details["multi_fill"] == {"zero": "same", "ones": "not reached: time limit",
                                       "max": "not reached: time limit"}


@pytest.mark.parametrize("elapsed, limit, want", [
    (60, 60, [10, 15, 30]),       # the run used the limit: the re-runs share half of it
    (5, 60, [10, 10, 10]),        # twice the run's time each, within the 55 s left
    (5, None, [10, 10, 10]),
])
def test_rerun_budget_is_shared(monkeypatch, elapsed, limit, want):
    """Re-runs that finish at once pass their share on; the three together stay within what
    the first run left of the limit, and at least half the limit."""
    from sem_ref import SemResult, machine

    from airlean.dispatch import Finding
    f = Finding(kind="oob-read", tier=DEFINITE, kernel="k", message="", line=1,
                thread=((0, 0, 0), (0, 0, 0)), details={})
    res = SemResult()
    res.findings, res.threadgroups_run, res.elapsed = [f], [(0, 0, 0)], elapsed
    seen = []

    def rerun(module, d, prefix, max_steps, seed, o, fill, wanted):
        seen.append(o.time_limit)
        r = SemResult()
        r.findings, r.threadgroups_run = [f], prefix
        return r, False
    monkeypatch.setattr(machine, "_run_once", rerun)
    machine._multi_fill(None, None, res, 1, 0, SemOptions(time_limit=limit))
    assert seen == pytest.approx(want, abs=0.1)
    assert f.tier == DEFINITE


def test_diffexec_ignores_words_of_a_cut_threadgroup(step_clock):
    """diffexec compares only bytes a finished threadgroup wrote: the store of the cut one may
    be overwritten later, so it is not compared, and the run is not full. The interpreter's
    run (tests/diffexec_ref.py) stops at its time limit, Lean's (diffexec.lean_run) at the step
    budget."""
    import diffexec_ref
    from test_sem_ir import mod

    from airlean.gpu import diffexec
    step_clock(5_000)
    store = ("  %p = getelementptr inbounds i32, i32 addrspace(1)* %out, i32 %gid\n"
             "  store i32 1, i32 addrspace(1)* %p, align 4\n")
    bufs = [BufferBinding(0, 16, data=bytes(16), data_valid=True),
            BufferBinding(1, 16, data=bytes(16), data_valid=True)]
    d = Dispatch(kernel="k", dispatch_kind="threads", grid=(4, 1, 1),
                 threads_per_threadgroup=(4, 1, 1), buffers=bufs)
    m = mod(store + LOOP.format(bound=100_000) + "  ret void")
    for A in (diffexec_ref.ref_run(m, d, time_limit=60),
              diffexec.lean_run(air_file(m), d, max_steps_per_thread=2_000)):
        assert A.unsupported is None and not A.full and A.tgs_run == []
        assert bytes(A.views[0].written) == bytes(16)


def test_step_budget_cut_is_not_a_whole_threadgroup():
    """A thread that exceeds its step budget stops the dispatch like the time limit does: its
    threadgroup ran in part, so it leaves threadgroups_run and is the cut threadgroup."""
    r = _ir_run(OOB + LOOP.format(bound=100_000), gen=False, max_steps_per_thread=2_000)
    assert (r.threadgroups_run, r.cut_threadgroup) == ([], (0, 0, 0))
    assert r.notes[-1] == "dispatch stopped after a nonterminating thread"
    assert [(f.kind, f.tier) for f in r.findings] == [("oob-write", DEFINITE),
                                                      ("nonterminating", SUSPECT)]


def test_step_budget_cut_counts_as_cut_in_coverage(tmp_path):
    """Coverage does not count a launch a step budget stopped as every threadgroup analysed."""
    d, index = _layer_norm(tmp_path)
    r = pipeline.analyze_dispatch(d, index, prefer_index=True, max_steps_per_thread=50)
    assert (r.unsupported, r.tgs, r.time_limited) == (None, (0, 4), True)
    assert analyze.coverage([d], [r]).time_limited == [(d.kernel, d.pid, d.seq, 0, 4)]
