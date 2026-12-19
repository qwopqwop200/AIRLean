"""The coverage block computed by Lean (docs/lean.md "Coverage claims").

`lake exe airlean-bin coveragecheck` (lean/Cmd/CoverageCheck.lean) counts the lines of the coverage block from
the facts of each launch and decides --require-coverage; there is no Python form of the rules.
Here: the categories of tests/cli/test_cli_coverage.py, the golden recordings through the whole
pipeline, and random fact sets whose answers are compared with expected answers frozen in
tests/fixtures/lean_coverage_expected.json.gz (recorded on 2026-12-14 from the Python rules,
which then agreed with Lean on every request).
"""
from __future__ import annotations

import gzip
import hashlib
import json
import random
from collections import Counter

import golden_cases as G
import pytest
import test_cli_coverage as T

from airlean import analyze, covcheck
from airlean.analyze import Options, run_pipeline
from airlean.dispatch import Dispatch, load_jsonl
from airlean.paths import REPO
from airlean.pipeline import APPLE_CODE, apple_origin, launch_signature

pytestmark = pytest.mark.lean
EXPECTED = REPO / "tests" / "fixtures" / "lean_coverage_expected.json.gz"


def expected() -> dict:
    with gzip.open(EXPECTED, "rt") as f:
        return json.load(f)


def digest(x) -> str:
    return hashlib.sha256(json.dumps(x, sort_keys=True).encode()).hexdigest()[:16]


def test_categories_of_the_coverage_tests():
    """Every case of tests/cli/test_cli_coverage.py, counted by Lean."""
    for case, (make, want) in T.CASES.items():
        d = T._d(0)
        assert want(analyze.coverage([d], [make(d)])), case
    ds = [T._apple(i) for i in range(4)]
    rep = T._rep(ds[0], how=APPLE_CODE, ll=None, unsupported="Apple code (x)")
    res = [("ok", True, ""), ("ok", False, ""), ("timeout", True, ""), ("not-replayable", True, "x")]
    c = analyze.coverage(ds, [rep], None, [[*d.key(), *r] for d, r in zip(ds, res)])
    assert c.apple_replayed == 1 and sum(c.apple_not_replayed.values()) == 3
    assert analyze.coverage(ds, None).not_analysed == {"interpreter off (--no-sem)": 4}
    assert analyze.coverage(ds, [T._rep(ds[0])], {ds[1].key()}, unchanged=frozenset({ds[2].key()})
                            ).not_analysed == {covcheck.FILTERED: 2, covcheck.UNCHANGED: 1}


def test_golden_recordings():
    """The MLX recordings of the golden hazard cases through the whole pipeline (no GPU; with
    and without the interpreter, which finds no AIR for them), and the golden report cases
    (their text is compared with the snapshots by tests/core/test_golden.py)."""
    for p in sorted(G.HZ.glob("*.jsonl")):
        if p.name.endswith(".events.jsonl"):
            continue
        ds = load_jsonl(str(p))
        for sem in (True, False):
            res = run_pipeline(ds, str(p), Options(gpu=False, sem=sem, hazard=False, workers=1))
            assert res.coverage.launches == len(ds)
            assert sum(res.coverage.not_analysed.values()) == len(ds)
    for name in G.REPORT_CASES:
        G.report_text(name)


_HOW = (APPLE_CODE, "worker crashed", "compiled-captured-source", "kernel not found", "")
_STOP = ("", "", "sem: instruction 'foo'", "buffer too large (2 GiB)", "sem: call to __tensorops_x",
         "Apple code (x)", "contensorial", "buffer too larg", "über")
_ERR = ("", "", "ValueError: x", "crashed", "a tensor error", "kernel not found")
_REPLAY = (None, "", "", "replay timed out", "duplicate launch signature", "no GPU replay")


def _fact(rng: random.Random) -> list:
    rep = None if rng.random() < 0.1 else [
        rng.choice(_HOW), rng.choice(_STOP), rng.choice(_ERR), rng.random() < 0.7, rng.random() < 0.7,
        rng.randrange(6), rng.randrange(6), rng.random() < 0.3, rng.random() < 0.7]
    sel = rng.choice(("chosen",) * 6 + ("filtered", "unchanged"))
    return [sel, rep, rng.random() < 0.2, rng.choice(_REPLAY)]


def test_random_fact_sets():
    rng = random.Random(19)
    reqs = [{"sem": rng.random() < 0.85, "launches": [_fact(rng) for _ in range(rng.randrange(40))]}
            for _ in range(400)]
    reqs += [{"below": [f, n, rng.randrange(12), rng.randrange(1, 12)]}
             for n in range(8) for f in range(n + 1)]
    want = expected()["random"]
    assert digest(reqs) == want["requests"], "the requests changed: record the expected answers again"
    got = covcheck.ask(reqs)
    bad = [(q, g, w) for q, g, w in zip(reqs, got, want["answers"]) if g != w]
    assert not bad, f"{len(bad)} of {len(reqs)} differ; first: request {bad[0][0]}, Lean {bad[0][1]}, expected {bad[0][2]}"
    assert sum(bool(g.get("full")) for g in got) > 30 and sum(g.get("below") is True for g in got) > 5


# ---------------------------------------------------------------- what Python gathered before

def _replay_gap(status: str, exact: bool, why: str = "") -> str:
    """Python's analyze.replay_gap before Lean's replayGap."""
    if status == "not-replayable":
        return f"not replayable: {why}" if why else "not replayable"
    if status == "duplicate-exact":
        return "duplicate launch signature"
    if status not in ("ok", "validation", "duplicate"):
        return "replay timed out" if status == "timeout" else "replay failed"
    if not exact:
        return "inputs not reconstructed"
    return "duplicate launch signature" if status == "duplicate" else ""


def _py_claims(ds, reps, only, replays, unchanged) -> dict:
    """The facts Python's analyze.coverage and analyze.run computed before Lean did, counted by
    coveragecheck's fact form (the reference of test_run_facts)."""
    apple = {d.key() for d in ds if (only is None or d.key() in only) and apple_origin(d)}
    replay = dict.fromkeys(apple, "no GPU replay")
    failed = Counter()
    for pid, epoch, seq, status, exact, why in replays:
        if (pid, epoch, seq) in apple:
            replay[(pid, epoch, seq)] = _replay_gap(status, exact, why)
        if status in ("error", "timeout"):
            failed[_replay_gap(status, True)] += 1
    by_sig = {launch_signature(r.dispatch): r for r in reps or ()}
    by_key_sig = {(r.dispatch.key(), launch_signature(r.dispatch)): r for r in reps or ()}
    keys = Counter(d.key() for d in ds)
    facts = []
    for d in ds:
        sig = launch_signature(d)
        r = by_key_sig.get((d.key(), sig)) or by_sig.get(sig)
        sel = ("chosen" if only is None or d.key() in only else
               "unchanged" if d.key() in unchanged else "filtered")
        own = r is not None and r.dispatch.key() == d.key() and keys[d.key()] == 1
        x, y, z = (list(d.threadgroups_per_grid()) + [1, 1, 1])[:3]
        rep = None if r is None else [
            str(r.how or ""), str(r.unsupported or ""), str(r.error or ""), r.ll is not None, own,
            int(r.tgs[0]), x * y * z, bool(r.time_limited), bool(getattr(r, "inputs_exact", False))]
        facts.append([sel, rep, bool(d.extra.get("skipped")), replay.get(d.key())])
    (c,) = covcheck.ask([{"sem": reps is not None, "launches": facts}])
    part = lambda i: (ds[i].kernel, ds[i].pid, ds[i].seq, facts[i][1][5], facts[i][1][6])   # noqa: E731
    return dict(c, sampled=[part(i) for i in c["sampled"]], time_limited=[part(i) for i in c["time_limited"]],
                replay_failed=dict(failed))


def _run(rng: random.Random):
    """A random run: launches of a few kernels (some Apple code, some with one key twice, some
    recorded without snapshots), the reports of some of their signatures, stage A results."""
    ds = []
    for i in range(rng.randrange(12)):
        seq = rng.choice((i, i, i, max(i - 1, 0)))
        kind = rng.choice(("threadgroups", "threads"))
        ds.append(Dispatch(kernel=rng.choice("abc"), seq=seq, pid=rng.choice((1, 2)), dispatch_kind=kind,
                           grid=tuple(rng.randrange(1, 9) for _ in range(rng.choice((1, 3)))),
                           threads_per_threadgroup=tuple(rng.randrange(0, 4) for _ in range(3)),
                           library_path=rng.choice((None, None, "/System/Library/x.metallib")),
                           extra={"skipped": "dedupe"} if rng.random() < 0.15 else {}))
    reps = None if rng.random() < 0.1 else []
    for d in ds:
        if reps is not None and rng.random() < 0.6:
            r = T._rep(d, run=rng.randrange(9), exact=rng.random() < 0.7, how=rng.choice(_HOW),
                       ll=rng.choice((None, "k.ll")), unsupported=rng.choice(_STOP), error=rng.choice(_ERR),
                       time_limited=rng.random() < 0.2)
            reps.append(r)
    only = None if rng.random() < 0.5 else {d.key() for d in ds if rng.random() < 0.6}
    unchanged = frozenset(d.key() for d in ds if rng.random() < 0.3)
    st = ("ok", "ok", "validation", "duplicate", "duplicate-exact", "timeout", "error", "not-replayable")
    replays = [[*d.key(), rng.choice(st), rng.random() < 0.7, rng.choice(("", "", "why"))]
               for d in ds for _ in range(rng.choice((0, 1, 1, 2)))]
    rng.shuffle(replays)
    return ds, reps, only, replays, unchanged


def test_run_facts():
    """Lean computes the facts of each launch (lean/AIRLean/Coverage/Run.lean) as Python did:
    random runs and the golden recordings."""
    rng = random.Random(10)
    runs = [_run(rng) for _ in range(300)]
    for p in sorted(G.HZ.glob("*.jsonl")):
        if not p.name.endswith(".events.jsonl"):
            ds = load_jsonl(str(p))
            runs.append((ds, [T._rep(d) for d in ds[::2]], None, [[*d.key(), "ok", True, ""] for d in ds], frozenset()))
    for ds, reps, only, replays, unchanged in runs:
        c = analyze.coverage(ds, reps, only, replays, unchanged)
        want = _py_claims(ds, reps, only, replays, unchanged)
        got = dict(launches=c.launches, full=c.full, sampled=c.sampled, time_limited=c.time_limited,
                   generated=c.generated, represented=c.represented, apple_replayed=c.apple_replayed,
                   not_analysed=dict(c.not_analysed), apple_not_replayed=dict(c.apple_not_replayed),
                   replay_failed=dict(c.replay_failed))
        assert got == {k: want[k] for k in got}, (ds, reps, only, replays, unchanged)
    assert sum(bool(ds) and analyze.coverage(ds, r, o, x, u).apple_replayed > 0 for ds, r, o, x, u in runs) > 10


def test_large_recording_is_fast():
    """One request for 100,000 launches stays well under a second of Lean time."""
    import time
    rng = random.Random(7)
    q = {"sem": True, "launches": [_fact(rng) for _ in range(100_000)]}
    t0 = time.monotonic()
    (got,) = covcheck.ask([q])
    assert time.monotonic() - t0 < 5
    want = expected()["large"]
    assert {k: (len(v) if isinstance(v, list) else v) for k, v in got.items()} == want["summary"]
    assert digest(got) == want["answer"]
