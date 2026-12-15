"""The candidates and selections Lean decides (lean/AIRLean/Verdict/Select.lean, verdictcheck):
the grid-loss launch check, the merges of findings, the caps of strong tiers and the multi-fill
decision, each against its former Python form (tests/select_ref.py) on random inputs."""
from __future__ import annotations

import random

import pytest
import select_ref as ref

from airlean import findings as FD, leanstageb
from airlean.dispatch import CONFIRMED, DEFINITE, SUSPECT, Dispatch, Finding
from airlean.pipeline import check_launch
from airlean.runopts import SemOptions, SemResult

pytestmark = pytest.mark.lean
TIERS = [CONFIRMED, DEFINITE, SUSPECT]


def test_grid_loss_launch_check():
    rng = random.Random(5)
    big = [1, 7, 1 << 20, (1 << 26) + 3, (1 << 32) - 1, 1 << 32, (1 << 32) + 5, (1 << 33) + 1]
    n = 0
    for _ in range(400):
        kind = rng.choice(["threads", "threadgroups"])
        grid = [rng.choice(big) for _ in range(rng.randint(1, 3))]
        tpt = [rng.choice([1, 2, 32, 64, 256, 1024]) for _ in range(3)]
        d = Dispatch(seq=0, kernel="k", grid=grid, threads_per_threadgroup=tpt, dispatch_kind=kind)
        got = [(f.message.split(" threads along ")[1][0], f.details["threadgroups_executed"],
                f.details["threadgroups_launched"]) for f in check_launch(d)]
        assert got == [(a, ran, groups) for a, _n, ran, groups in ref.grid_losses(grid, tpt, kind)]
        assert all(f.tier == DEFINITE and FD.tier_violation(f) is None for f in check_launch(d))
        n += bool(got)
    assert n > 100


def _finding(rng, i):
    return Finding(kind=rng.choice(["race", "oob-read"]), tier=rng.choice(TIERS), kernel=rng.choice("ab"),
                   line=rng.randint(1, 3), message=rng.choice(["m", "n", f"x{i}"]),
                   witness=rng.choice([None, (0, 0, rng.randint(0, 3)), (1, 0, 2)]),
                   details=rng.choice([{}, {"code": "c"}, {"source": "symb"}]))


def test_merges():
    rng = random.Random(7)
    stage = lambda f: (f.key(), f.details.get("source", "sem"))  # noqa: E731
    for _ in range(300):
        fs = [_finding(rng, i) for i in range(rng.randint(0, 25))]
        assert [id(f) for f in FD.merge_findings(fs)] == [id(f) for f in ref.merge_findings(fs)]
        assert [id(f) for f in FD.merge_findings(fs, key=stage)] == [id(f) for f in ref.merge_findings(fs, key=stage)]
        k = lambda f: (f.kernel, f.line)  # noqa: E731
        assert [id(f) for f in FD.keep_strongest(fs, key=k, order=None)] == [
            id(f) for f in ref.strongest_by_rank(fs, k)]
        new = [_finding(rng, i) for i in range(rng.randint(0, 6))]
        got, want = FD.merge_new(fs, new), ref.merge_new(fs, new)
        assert [[id(f) for f in x] for x in got] == [[id(f) for f in x] for x in want]


def test_caps():
    rng = random.Random(9)
    for _ in range(50):
        fs = [_finding(rng, i) for i in range(rng.randint(1, 10))]
        capped = [rng.random() < 0.5 for _ in fs]
        assert FD.cap_strong(fs, capped) == [ref.cap_tier(f.tier, c) for f, c in zip(fs, capped)]


def test_multi_fill_decision():
    """leanstageb.multi_fill with stand-in re-runs: Lean's outcomes and tiers are the reference's."""
    rng = random.Random(13)
    keys = [("race", 3), ("oob-read", 5), ("race", 9)]
    for _ in range(200):
        res = SemResult()
        res.threadgroups_run = [(0, 0, 0), (1, 0, 0)]
        res.findings = [Finding(kind=k, tier=DEFINITE, kernel="k", line=ln, message="m", thread=((0, 0, 0), (0, 0, 0)))
                        for k, ln in rng.sample(keys, rng.randint(1, 3))]
        defs = [(f.kind, f.line) for f in res.findings]
        runs = []
        for _fill in SemOptions().fills:
            r = SemResult()
            r.threadgroups_run = [(0, 0, 0)]     # the prefix up to the witnesses
            r.findings = [Finding(kind=k, tier=rng.choice(TIERS), kernel="k", line=ln, message="m")
                          for k, ln in keys if rng.random() < 0.6]
            stop = rng.choice([None, None, "time limit"])
            if stop:
                r.notes.append("time limit reached; remaining threadgroups skipped")
            runs.append(r)
        it = iter(runs)
        leanstageb.multi_fill(None, None, res, 1, 0, SemOptions(), run_once=lambda *a: (next(it), False))
        want = ref.multi_fill(defs, [("time limit" if any(n.startswith("time limit") for n in r.notes) else None,
                                      [(g.kind, g.line, g.tier) for g in r.findings]) for r in runs])
        got = [(list(f.details["multi_fill"].values()), f.tier) for f in res.findings]
        assert got == want
