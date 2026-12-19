"""Known-bug regression suite (BUGS.md section B) on committed fixtures, no GPU needed.

For each upstream bug that a sanitizer stage catches, tests/fixtures/regress/ holds one recorded
dispatch and the single-kernel AIR of the shipped (buggy) and the fixed kernel (rebuild with
scripts/make_regression_fixtures.py):
  buggy kernel + recorded dispatch -> a CONFIRMED/DEFINITE finding of the expected kind
  fixed kernel + same dispatch     -> no CONFIRMED/DEFINITE finding at all
The fast check of both, on the manifest's threadgroup sample, is the golden case of each fixture
(tests/core/test_golden.py, which compares the verdicts with the manifest); here the `slow` variants
run the analyser's default threadgroup selection, and a time budget keeps the boundary.
The launch-limit bug (#4717) is host-side: the 0.32.4 launch must be flagged, the launches
MLX 0.32.5 makes for the same call must not.

Not covered here: #4430's fixed twin (the strided-scan kernel signature changed at HEAD, so the
old launch cannot drive it); the full multi-dispatch sort chain of #4807 (only the partition
dispatch with the race is kept; its 16 MB input snapshots are dropped because the race does not
depend on the data).  `airlean regress --fixed-air head` covers the complete recordings.
"""
from __future__ import annotations

import gzip
import json
from pathlib import Path

import pytest

from airlean.dispatch import CONFIRMED, DEFINITE, Dispatch
from airlean.engine.pipeline import check_launch

FX = Path(__file__).parents[1] / "fixtures" / "regress"
MANIFEST = json.loads((FX / "manifest.json").read_text())
SEM_CASES = [c for c in MANIFEST if "buggy_ll" in c]
LAUNCH_CASES = [c for c in MANIFEST if "launch-limit" in c["expect"]]


def _dispatches(name: str) -> list:
    with gzip.open(FX / name, "rt") as f:
        return [Dispatch.from_json(line) for line in f if line.strip()]


def _ll(tmp_path_factory, name: str) -> str:
    out = tmp_path_factory.mktemp("ll") / name[:-3]
    out.write_bytes(gzip.decompress((FX / name).read_bytes()))
    return str(out)


def _run(ll: str, d: Dispatch, tg_sample="auto"):
    from air_ref.parse import load_kernel
    from sem_ref import SemOptions, run_dispatch
    mod = load_kernel(ll, d.kernel)
    if tg_sample != "auto":
        tg_sample = [tuple(x) for x in tg_sample]
    res = run_dispatch(mod, d, tg_sample=tg_sample, options=SemOptions(time_limit=600))
    assert res.unsupported is None, res.unsupported
    return res


def _bugs(findings):
    return [f for f in findings if f.tier in (CONFIRMED, DEFINITE)]


# The golden cases run the threadgroups listed in the manifest's `tg_sample` (the bug shows in
# every threadgroup of those launches); these run the analyser's default selection.
FULL = [pytest.param(c, id=c["id"], marks=pytest.mark.slow) for c in SEM_CASES if "tg_sample" in c]


@pytest.mark.parametrize("case", FULL)
def test_full_launch(case, tmp_path_factory):
    (d,) = _dispatches(case["dispatch"])
    res = _run(_ll(tmp_path_factory, case["buggy_ll"]), d)
    assert set(f.kind for f in _bugs(res.findings)) & set(case["expect"])
    if "fixed_ll" in case:
        res = _run(_ll(tmp_path_factory, case["fixed_ll"]), d)
        assert _bugs(res.findings) == [], [(f.kind, f.line, f.message) for f in _bugs(res.findings)]


@pytest.mark.parametrize("case", [pytest.param(c, id=c["id"]) for c in SEM_CASES])
def test_budget_cut_keeps_the_boundary(case, tmp_path_factory):
    """With tg_sample="all" a time limit runs a prefix of Machine.tg_list. A
    budget of only the grid's corners (fewer threadgroups than the grid, except for the 1- and
    2-group launches) still gives the DEFINITE. For the launches whose manifest sample is
    threadgroup (0, 0, 0), the golden case already ran that prefix."""
    import itertools

    from air_ref.parse import load_kernel
    from sem_ref import SemOptions
    from sem_ref.machine import Machine
    (d,) = _dispatches(case["dispatch"])
    ll = _ll(tmp_path_factory, case["buggy_ll"])
    M = Machine(load_kernel(ll, d.kernel), d, SemOptions(), 0, 1)
    X, Y, Z = (list(d.threadgroups_per_grid()) + [1, 1, 1])[:3]
    k = len({(x, y, z) for x in (0, X - 1) for y in (0, Y - 1) for z in (0, Z - 1)})
    budget = list(itertools.islice(M.tg_list("all"), k))
    assert k < X * Y * Z or X * Y * Z <= 2
    if "tg_sample" in case:
        assert budget[:len(case["tg_sample"])] == [tuple(c) for c in case["tg_sample"]]
        return
    res = _run(ll, d, budget)
    assert {f.kind for f in res.findings if f.tier == DEFINITE} & set(case["expect"])


@pytest.mark.parametrize("case", [pytest.param(c, id=c["id"]) for c in LAUNCH_CASES])
def test_launch_limit(case):
    (d,) = _dispatches(case["dispatch"])
    fs = check_launch(d)
    assert [f.kind for f in fs] == ["launch-limit"] and fs[0].tier == DEFINITE
    fixed = _dispatches(case["fixed_dispatches"])
    assert fixed, "no fixed-version launches in the fixture"
    assert [f for x in fixed for f in check_launch(x)] == []


def test_manifest_covers_section_b():
    """Every sanitizer-found MLX/PyTorch bug of BUGS.md section B has a fixture."""
    refs = {c["upstream"] for c in MANIFEST}
    for ref in ("ml-explore/mlx#4772", "ml-explore/mlx#4740", "ml-explore/mlx#4430",
                "ml-explore/mlx#4750", "ml-explore/mlx#4653", "ml-explore/mlx#4807",
                "ml-explore/mlx#4717", "pytorch/pytorch#207900"):
        assert ref in refs
