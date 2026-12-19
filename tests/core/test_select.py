"""The candidates and selections Lean decides (lean/AIRLean/Verdict/Select.lean, verdictcheck):
the grid-loss launch check, the merges of findings, the caps of strong tiers and the multi-fill
decision, each pinned to frozen Lean answers in tests/fixtures/lean_answers/select.json."""
from __future__ import annotations

import json
import random
from pathlib import Path

import pytest

from airlean.dispatch import CONFIRMED, DEFINITE, SUSPECT, Dispatch, Finding
from airlean.engine import findings as FD
from airlean.engine.pipeline import check_launch
from airlean.engine.runopts import SemOptions, SemResult
from airlean.lean import stageb as leanstageb

pytestmark = pytest.mark.lean
TIERS = [CONFIRMED, DEFINITE, SUSPECT]
FROZEN = json.loads((Path(__file__).parents[1] / "fixtures" / "lean_answers" / "select.json").read_text())


def test_grid_loss_launch_check():
    rng = random.Random(5)
    big = [1, 7, 1 << 20, (1 << 26) + 3, (1 << 32) - 1, 1 << 32, (1 << 32) + 5, (1 << 33) + 1]
    n = 0
    for want in FROZEN["grid_losses"]:
        kind = rng.choice(["threads", "threadgroups"])
        grid = [rng.choice(big) for _ in range(rng.randint(1, 3))]
        tpt = [rng.choice([1, 2, 32, 64, 256, 1024]) for _ in range(3)]
        d = Dispatch(seq=0, kernel="k", grid=grid, threads_per_threadgroup=tpt, dispatch_kind=kind)
        got = [[f.message.split(" threads along ")[1][0], f.details["threadgroups_executed"],
                f.details["threadgroups_launched"]] for f in check_launch(d)]
        assert got == want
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
    k = lambda f: (f.kernel, f.line)  # noqa: E731
    for want in FROZEN["merges"]:
        fs = [_finding(rng, i) for i in range(rng.randint(0, 25))]
        idx = {id(f): i for i, f in enumerate(fs)}
        new = [_finding(rng, i) for i in range(rng.randint(0, 6))]
        all_idx = {**idx, **{id(f): len(fs) + i for i, f in enumerate(new)}}
        m1 = [idx[id(f)] for f in FD.merge_findings(fs)]
        m2 = [idx[id(f)] for f in FD.merge_findings(fs, key=stage)]
        m3 = [idx[id(f)] for f in FD.keep_strongest(fs, key=k, order=None)]
        m4a, m4b = FD.merge_new(fs, new)
        assert [m1, m2, m3, [all_idx[id(f)] for f in m4a], [all_idx[id(f)] for f in m4b]] == want


def test_caps():
    rng = random.Random(9)
    for want in FROZEN["caps"]:
        fs = [_finding(rng, i) for i in range(rng.randint(1, 10))]
        capped = [rng.random() < 0.5 for _ in fs]
        assert FD.cap_strong(fs, capped) == want


def test_multi_fill_decision():
    """leanstageb.multi_fill with stand-in re-runs matches frozen Lean outcomes and tiers."""
    rng = random.Random(13)
    keys = [("race", 3), ("oob-read", 5), ("race", 9)]
    for want in FROZEN["multi_fill"]:
        res = SemResult()
        res.threadgroups_run = [(0, 0, 0), (1, 0, 0)]
        res.findings = [Finding(kind=k, tier=DEFINITE, kernel="k", line=ln, message="m", thread=((0, 0, 0), (0, 0, 0)))
                        for k, ln in rng.sample(keys, rng.randint(1, 3))]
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
        got = [[list(f.details["multi_fill"].values()), f.tier] for f in res.findings]
        assert got == want


def test_multi_fill_requires_two_distinct_fills():
    """verdictcheck multi_fill must require at least two distinct non-empty fills for DEFINITE."""
    from airlean.lean import verdict

    one = verdict.decide("multi_fill single", {
        "op": "multi_fill",
        "findings": [["oob-read", 5]],
        "runs": [{"fill": "zero", "tiers": [["oob-read", 5, DEFINITE]]}],
    })
    assert one["tiers"] == [SUSPECT]

    dup = verdict.decide("multi_fill duplicate", {
        "op": "multi_fill",
        "findings": [["oob-read", 5]],
        "runs": [
            {"fill": "zero", "tiers": [["oob-read", 5, DEFINITE]]},
            {"fill": "zero", "tiers": [["oob-read", 5, DEFINITE]]},
        ],
    })
    assert dup["tiers"] == [SUSPECT]

    two = verdict.decide("multi_fill distinct", {
        "op": "multi_fill",
        "findings": [["oob-read", 5]],
        "runs": [
            {"fill": "zero", "tiers": [["oob-read", 5, DEFINITE]]},
            {"fill": "ones", "tiers": [["oob-read", 5, DEFINITE]]},
        ],
    })
    assert two["tiers"] == [DEFINITE]
