"""The Lean decider of the inter-dispatch verdicts (airlean.hazard.lean, `lake exe airlean-bin hazardcheck`,
docs/lean.md "Inter-dispatch rules"), by expected values: the questions and answers of random
traces, access sets and observations (tests/fixtures/lean_answers/hazardcheck.json.gz, frozen
from the last run in which the Python rules that Lean replaced agreed with it on every answer,
except three race tiers the ICB measurement changed, docs/lean.md),
the recordings under tests/fixtures, and hand-made cases."""
from __future__ import annotations

import gzip
import json
import random
import subprocess
from collections import Counter
from pathlib import Path

import pytest
from bindings_ref import fence_ops, pairs, trace_rows
from conftest import lean_bin
from test_hazard import TraceBuilder
from test_lean import _random_events

from airlean import hazard
from airlean.dispatch import SUSPECT
from airlean.errors import ToolError

pytestmark = pytest.mark.lean
FIXTURES = Path(__file__).resolve().parents[1] / "fixtures"
ANSWERS = FIXTURES / "lean_answers" / "hazardcheck.json.gz"


@pytest.fixture(scope="module")
def exe() -> Path:
    return lean_bin("hazardcheck") / "hazardcheck"


def _ask(exe: Path, qs: list) -> list:
    r = subprocess.run([str(exe)], input="".join(json.dumps(q) + "\n" for q in qs),
                       capture_output=True, text=True, timeout=600)
    assert r.returncode == 0, r.stderr
    out = [json.loads(x) for x in r.stdout.splitlines()]
    assert len(out) == len(qs) and not any("error" in o for o in out), out[:3]
    return out


@pytest.fixture(scope="module")
def frozen() -> dict:
    with gzip.open(ANSWERS, "rt") as f:
        return json.load(f)


def _answers(exe, frozen, name: str) -> list:
    """Lean's answers to the frozen questions `name` equal the frozen answers (the keys they
    have); the frozen answers."""
    cases = frozen[name]
    got = _ask(exe, [q for q, _a in cases])
    for g in got:          # the pair texts (6th element) are newer than the frozen answers
        if "pairs" in g:
            g["pairs"]["pairs"] = [p[:5] for p in g["pairs"]["pairs"]]
    bad = [(q, a, g) for (q, a), g in zip(cases, got) if {k: g.get(k) for k in a} != a]
    assert not bad, bad[0][1:]
    return [a for _q, a in cases]


def _tiers(answers, key) -> Counter:
    return Counter(x[2] if isinstance(x, list) else x for a in answers for x in a[key])


def test_order_and_relation(exe, frozen):
    """CmdOrder.verdictFast and HazardRules.relation on every pair of operations sharing a
    buffer of 30 random traces (`order`, and `race` with no conflicting byte)."""
    ans = _answers(exe, frozen, "order_and_relation")
    assert set(Counter(o for a in ans for o in a["order"])) == {"o", "s", "u"}
    assert {r[1] for a in ans for r in a["race"]} >= {
        "concurrent-encoder", "concurrent-encoder-partial-barrier", "cross-encoder",
        "cross-command-buffer", "cross-queue", "cross-queue-tracked", "cross-queue-serialized"}
    assert _tiers(ans, "race").keys() == {"none", "suspect"}


def test_race_tier(exe, frozen):
    """dispatch-race tiers (HazardRules.raceTier) from random access sets (their conflicting
    bytes, access.decide), with blits, indirect commands, Metal 4 queues and MLX fence kernels."""
    t = _tiers(_answers(exe, frozen, "race_tier"), "race")
    assert t["definite"] > 30 and t["suspect"] > 300


def test_launch_tier(exe, frozen):
    """launch-limit tiers (HazardRules.Launch) of random launches."""
    (a,) = _answers(exe, frozen, "launch_tier")
    assert {tuple(x) for x in a["launch"]} >= {("none", "none"), ("definite", "none"),
                                               ("none", "definite"), ("none", "suspect")}


def test_gpu_error_tier(exe, frozen):
    """gpu-error tiers (HazardRules.gpuErrorTier) of random failed command buffers."""
    t = _tiers(_answers(exe, frozen, "gpu_error_tier"), "gpu_error")
    assert t["confirmed"] > 10 and t["suspect"] > 10


def test_host_tier(exe, frozen):
    """host-race tiers (HazardRules.hostTier) of random guard traps with random access sets,
    statuses, snapshot bytes and MLX fence words."""
    t = _tiers(_answers(exe, frozen, "host_tier"), "host")
    assert t.keys() == {"definite", "suspect", "none"}


def test_host_skips(exe, frozen):
    """The trace-derived host-race conditions (not committed before the trap, completed or
    waited for, a completed status, an event value the host saw, the fence word of an MLX fence
    kernel) on the most racing observations: what lean.host_open asks."""
    t = _tiers(_answers(exe, frozen, "host_skips"), "host")
    assert t["none"] > 100 and t["definite"] > 10


def test_pairs(exe, frozen):
    """HazardPairs.pairs on random traces and binding modes: every candidate pair the ordering
    does not settle, with its verdict and relation (pairs_complete)."""
    ans = _answers(exe, frozen, "pairs")
    ps = [p for a in ans for p in a["pairs"]["pairs"]]
    assert len(ps) > 150 and {p[3] for p in ps} == {"s", "u"}
    assert all(a["pairs"]["trusted"] and a["pairs"]["found"] == len(a["pairs"]["pairs"]) for a in ans)


def test_pair_texts(exe, tmp_path):
    """Each candidate pair carries Lean's text (HazardWhy.pairWhy): the relation's for an
    unordered pair, with the timing note for a serialized one; an undecided pair says so and
    claims no order. lean.pairs takes it as Pair.why."""
    t, mw, fences = _trace_with_pairs(tmp_path, 5)
    base = {"trace": trace_rows(t, mw, fences), "fence_ops": fence_ops(fences)}
    full, poor = _ask(exe, [dict(base, pairs={"modes": []}), dict(base, pairs={"modes": [], "budget": 0})])
    for _a, _b, _u, v, rel, why in full["pairs"]["pairs"] + poor["pairs"]["pairs"]:
        if v.startswith("!"):
            assert why == f"Lean did not decide their order ({v[1:]})"
        else:
            assert why and ("serialised by timing" in why) == (v == "s"), (v, rel, why)
    ps = pairs(t, mw, fences, {}, [])
    want = {(a, b, u): (rel + "-serialized" * (v == "s"), why) for a, b, u, v, rel, why in full["pairs"]["pairs"]}
    assert {(p.a.n, p.b.n, p.uid): (p.relation, p.why) for p in ps} == want


def test_repeated_ids_fail_closed(exe, tmp_path):
    """A command buffer or encoder id listed twice is outside CmdOrderFastComplete.verdictFast_eq
    (KeysUnique): every order and race question is an error, never a verdict."""
    t, mw, fences = _trace_with_pairs(tmp_path, 1)
    a, b = t.ops[0], next(o for o in t.ops[1:] if set(o.bufs) & set(t.ops[0].bufs))
    u = next(iter(set(a.bufs) & set(b.bufs)))
    q = trace_rows(t, mw, fences)
    for key in ("cbs", "encs"):
        bad = dict(q, **{key: q[key] + q[key][:1]})
        (got,) = _ask(exe, [{"trace": bad, "order": [[a.n, b.n, u]], "race": [[a.n, b.n, u, []]]}])
        assert got["order"][0].startswith("!") and got["race"][0].startswith("!"), got


def _trace_with_pairs(tmp_path: Path, need: int):
    """A random trace (tests/lean/test_lean.py) with at least `need` candidate pairs when every
    binding may write: (t, mw, fences)."""
    rng = random.Random(19)
    for i in range(200):
        evs, fences = _random_events(rng)
        p = tmp_path / f"{i}.events.jsonl"
        p.write_text("".join(json.dumps(dict(e, pid=1, n=k)) + "\n" for k, e in enumerate(evs)))
        (t,) = hazard.load_traces(p).values()
        fences = {op.n: fences[op.seq] for op in t.ops if op.seq in fences}
        if len(t.encs) > 1 and len(pairs(t, lambda op, u: True, fences, {}, [])) >= need:
            return t, (lambda op, u: True), fences
    raise AssertionError("no trace")


def test_pairs_untrusted(exe, tmp_path):
    """A trace with a repeated encoder id: every candidate pair is reported undecided."""
    t, mw, fences = _trace_with_pairs(tmp_path, 2)
    q = trace_rows(t, mw, fences)
    q["encs"].append(q["encs"][0])
    (o,) = _ask(exe, [{"trace": q, "pairs": {"modes": []}}])
    vs = [p[3] for p in o["pairs"]["pairs"]]
    assert vs and all(v == "!trace not well formed" for v in vs) and not o["pairs"]["trusted"]


def test_pairs_cap_and_budget(exe, tmp_path):
    """Past `cap` pairs are counted, not kept; past `budget` full verdicts the answer is
    undecided."""
    t, mw, fences = _trace_with_pairs(tmp_path, 5)
    base = {"trace": trace_rows(t, mw, fences), "fence_ops": fence_ops(fences)}
    full, cut, poor = _ask(exe, [dict(base, pairs={"modes": []}), dict(base, pairs={"modes": [], "cap": 2}),
                                 dict(base, pairs={"modes": [], "budget": 0})])
    want = {(a, b, u): v for a, b, u, v, *_ in full["pairs"]["pairs"]}
    assert cut["pairs"]["found"] == len(want) and len(cut["pairs"]["pairs"]) == 2
    assert {(a, b, u) for a, b, u, *_ in poor["pairs"]["pairs"]} >= set(want)
    assert all(v in ("!not decided", want.get((a, b, u))) for a, b, u, v, *_ in poor["pairs"]["pairs"])


def test_lean_pairs_operations_far_apart(exe, tmp_path):
    """x -> y by a barrier, z on another queue: hazardcheck pairs x-z as well as y-z (a frontier
    that keeps only y would lose x-z), and check_recording reports both."""
    tb = TraceBuilder(tmp_path)
    tb.buffer("X")
    tb.e(ev="cb", cb=1, q=100, unretained=1)
    tb.e(ev="enc", enc=10, cb=1, kind="compute", concurrent=True)
    tb.dispatch(10, 1, "x", ["X"])
    tb.e(ev="barrier", enc=10, cb=1, scope=1)
    tb.dispatch(10, 1, "y", ["X"])
    tb.e(ev="end", enc=10, cb=1)
    tb.e(ev="commit", cb=1)
    tb.e(ev="cb", cb=2, q=200, unretained=1)
    tb.e(ev="enc", enc=20, cb=2, kind="compute", concurrent=False)
    tb.dispatch(20, 2, "z", ["X"])
    tb.e(ev="end", enc=20, cb=2)
    tb.e(ev="commit", cb=2)
    got = sorted((f.details["seq_a"], f.details["seq_b"]) for f in tb.findings() if f.kind == "dispatch-race")
    assert got == [(0, 2), (1, 2)]


# The recordings under tests/fixtures whose ordering trace repeats an id: an exec recorded before
# format 1.1 (no epochs) puts two process images under one pid, so command buffer, encoder and
# operation ids repeat. Lean reads the trace from the events file (lean/AIRLean/Rec/Trace.lean)
# and sees the repeated ids, which Python's dicts merged: it decides nothing on that trace (the
# pairing is not checked, the candidate pairs it reports stay SUSPECT, with a note). Every other
# recording has no inter-dispatch finding.
REPEATED_IDS = {"formats/v0/r.jsonl", "formats/v1.0/r.jsonl"}


@pytest.mark.filterwarnings("ignore:.*is gone:airlean.record.reader.RecordingWarning")
@pytest.mark.parametrize("name", sorted(str(p.relative_to(FIXTURES))[:-len(".events.jsonl")]
                                         for p in FIXTURES.rglob("*.events.jsonl")))
def test_recordings(exe, name, tmp_path):
    src = FIXTURES / name
    for f in src.parent.glob(src.name + "*"):
        data = f.read_bytes()
        (tmp_path / f.name.removesuffix(".gz")).write_bytes(gzip.decompress(data) if f.suffix == ".gz" else data)
    notes: list = []
    fs = hazard.check_recording(tmp_path / src.name, gpu=False, notes=notes)
    gaps = [u for w, u in notes if "could not check the dispatch-race pairing" in w]
    if name not in REPEATED_IDS:
        assert fs == [] and gaps == []
        return
    assert fs and {(f.kind, f.tier) for f in fs} == {("dispatch-race", SUSPECT)} and gaps == [False]
    assert any("a command buffer or encoder id is repeated" in w for w, _ in notes)


def test_no_hazardcheck_is_exit_4(tmp_path, monkeypatch):
    """Without a current hazardcheck the inter-dispatch checker stops the run (ToolError, exit
    4, naming `airlean setup --lean`); merge_into passes it on."""
    tb = TraceBuilder(tmp_path)
    tb.buffer("X")
    tb.e(ev="cb", cb=1, q=100, unretained=1)
    tb.e(ev="enc", enc=10, cb=1, kind="compute", concurrent=True)
    tb.dispatch(10, 1, "x", ["X"])
    tb.dispatch(10, 1, "y", ["X"])
    tb.e(ev="end", enc=10, cb=1)
    tb.e(ev="commit", cb=1)
    rec = tb.write()
    monkeypatch.setattr("airlean.lean.exe.BIN", tmp_path / "missing")
    with pytest.raises(ToolError, match="no hazardcheck .run `airlean setup --lean`"):
        hazard.check_recording(rec, sem=False, gpu=False)


def test_unwritten_rule(exe):
    """unwritten-read: DEFINITE exactly when every observation holds (HazardRules.unwrittenTier)."""
    import itertools
    rows = [list(r) for r in itertools.product([True, False], [True, False, None], [True, False],
                                               [True, False], [True, False], [True, False])]
    (got,) = _ask(exe, [{"unwritten": rows}])
    assert got["unwritten"] == ["definite" if r == [True, True, False, False, False, True] else "suspect"
                                for r in rows]


def test_caps_and_confirmations(exe):
    """The rules hazard applied in Python before Lean (HazardCaps): no DEFINITE or CONFIRMED from
    a run that read generated bytes, nor across a gap in the events for a kind that rests on the
    ordering; a DEFINITE race CONFIRMED by a replay that differed while the serialised result
    was stable; a launch-limit CONFIRMED by a sentinel replay that changed nothing while its
    control changed something."""
    import itertools
    tiers = ["none", "suspect", "definite", "confirmed"]
    kinds = ["dispatch-race", "host-race", "unwritten-read", "race", "launch-limit", "gpu-error"]
    cap = [[k, t, g, lost] for k, t, g, lost in itertools.product(kinds, tiers, [False, True], [False, True])]
    race = [["race", t, ok, st, d] for t, ok, st, d in itertools.product(tiers, [False, True], [False, True], [0, 2])]
    launch = [["launch", t, ok, u, c] for t, ok, u, c in itertools.product(tiers, *[[False, True]] * 3)]
    (got,) = _ask(exe, [{"cap": cap, "confirm": race + launch}])

    def capped(k, t, g, lost):
        strong = t in ("definite", "confirmed")
        return "suspect" if strong and (g or lost and k not in ("launch-limit", "gpu-error")) else t

    def skipped(ok, u, c):
        return None if not ok or (u and not c) else u
    assert got["cap"] == [capped(*r) for r in cap]
    assert got["confirm"] == (
        ["confirmed" if t == "definite" and ok and st and d else t for _k, t, ok, st, d in race]
        + [["confirmed" if t == "definite" and skipped(ok, u, c) else t, skipped(ok, u, c)]
           for _k, t, ok, u, c in launch])


_M4_DISP = 1 << 27
_M4_BLIT = 1 << 28
_M4_BYTE = [0, 1, 0, 1, 0, 0, True, True, 2, 1, 0, 0, 1, 1, 1, 1]   # exact RAW witness (1 -> 2)


def _m4_check(exe, tmp_path, name: str, evs: list):
    p = tmp_path / f"{name}.events.jsonl"
    p.write_text("".join(json.dumps(dict(e, pid=1, n=i)) + "\n" for i, e in enumerate(evs)))
    (t,) = hazard.load_traces(p).values()
    mw = lambda op, u: True                                         # noqa: E731
    a, b = t.ops[0], t.ops[-1]
    u = next(iter(a.bufs))
    q = {"trace": trace_rows(t, mw, {}), "ctx": {"blits": [], "icb": [], "mtl4": t.mtl4, "efault": False},
         "order": [[a.n, b.n, u]], "race": [[a.n, b.n, u, [_M4_BYTE]]]}
    (ans,) = _ask(exe, [q])
    return ans["order"][0], ans["race"][0]


def test_metal4_ordering_rules(exe, tmp_path):
    """Metal 4 ordering in CmdOrder/HazardRules: intra-encoder barriers (vis != 0 orders, vis == 0
    is partial/SUSPECT), consumer/producer queue barriers (same CB & across CBs on one queue),
    fences with compute stages, queue events (cross-queue & host wait), no automatic hazard
    tracking on tracked buffers, DEFINITE on measured Metal 4 relations (intra, cross-encoder,
    cross-CB, cross-queue), and SUSPECT cap on unmeasured Metal 4 cases (vis=0 barriers, mixed
    Metal 3/4, blits, ICBs)."""
    tracked = {"ev": "buffer", "uid": 9, "hazard": "tracked"}
    op = lambda enc, cb: {"ev": "dispatch", "enc": enc, "cb": cb, "bufs": [["x", 9]]}  # noqa: E731

    # 1. Intra-encoder: unordered (DEFINITE, measured 50/50), vis=1 ordered, vis=0 partial/SUSPECT
    def intra(bar):
        return [tracked, {"ev": "mtl4", "q": 100}, {"ev": "cb", "cb": 1, "q": 0, "unretained": 1, "mtl4": 1},
                {"ev": "enc", "enc": 10, "cb": 1, "kind": "compute", "concurrent": 1, "mtl4": 1},
                op(10, 1), *bar, op(10, 1), {"ev": "end", "enc": 10}, {"ev": "commit", "cb": 1, "q": 100}]

    assert _m4_check(exe, tmp_path, "intra_none", intra([])) == ("u", ["u", "concurrent-encoder", "definite"])
    assert _m4_check(exe, tmp_path, "intra_ok", intra([
        {"ev": "barrier", "enc": 10, "after": _M4_DISP, "before": _M4_DISP, "vis": 1}])) == (
        "o", ["o", "concurrent-encoder-partial-barrier", "none"])
    assert _m4_check(exe, tmp_path, "intra_vis0", intra([
        {"ev": "barrier", "enc": 10, "after": _M4_DISP, "before": _M4_DISP, "vis": 0}])) == (
        "u", ["u", "concurrent-encoder-partial-barrier", "suspect"])
    # Stage-exact Metal 4 intra-encoder barrier: BLIT->DISP does NOT order two compute dispatches,
    # while BLIT->DISP DOES order a blit before a compute dispatch.
    assert _m4_check(exe, tmp_path, "intra_blit_disp_mismatch", intra([
        {"ev": "barrier", "enc": 10, "after": _M4_BLIT, "before": _M4_DISP, "vis": 1}])) == (
        "u", ["u", "concurrent-encoder-partial-barrier", "suspect"])
    intra_blit_to_disp = [
        tracked, {"ev": "mtl4", "q": 100}, {"ev": "cb", "cb": 1, "q": 0, "unretained": 1, "mtl4": 1},
        {"ev": "enc", "enc": 10, "cb": 1, "kind": "compute", "concurrent": 1, "mtl4": 1},
        {"ev": "blit", "enc": 10, "cb": 1, "op": "fill", "dst": ["x", 9], "dst_off": 0, "size": 4, "value": 1},
        {"ev": "barrier", "enc": 10, "after": _M4_BLIT, "before": _M4_DISP, "vis": 1},
        op(10, 1), {"ev": "end", "enc": 10}, {"ev": "commit", "cb": 1, "q": 100}]
    assert _m4_check(exe, tmp_path, "intra_blit_disp_match", intra_blit_to_disp)[0] == "o"

    # 2. No automatic hazard tracking on tracked buffers across encoders or CBs on the same queue
    no_track_cb = [tracked, {"ev": "mtl4", "q": 100},
                   {"ev": "cb", "cb": 1, "q": 0, "unretained": 1, "mtl4": 1},
                   {"ev": "enc", "enc": 10, "cb": 1, "kind": "compute", "concurrent": 1, "mtl4": 1}, op(10, 1),
                   {"ev": "end", "enc": 10}, {"ev": "commit", "cb": 1, "q": 100},
                   {"ev": "cb", "cb": 2, "q": 0, "unretained": 1, "mtl4": 1},
                   {"ev": "enc", "enc": 20, "cb": 2, "kind": "compute", "concurrent": 1, "mtl4": 1}, op(20, 2),
                   {"ev": "end", "enc": 20}, {"ev": "commit", "cb": 2, "q": 100}]
    assert _m4_check(exe, tmp_path, "no_track_cb", no_track_cb) == ("u", ["u", "cross-command-buffer", "definite"])

    # 3. Consumer & producer queue barriers: same CB and across CBs on the same queue
    def same_cb_qb(qb1, qb2):
        return [tracked, {"ev": "mtl4", "q": 100}, {"ev": "cb", "cb": 1, "q": 0, "unretained": 1, "mtl4": 1},
                {"ev": "enc", "enc": 10, "cb": 1, "kind": "compute", "concurrent": 1, "mtl4": 1}, op(10, 1), *qb1,
                {"ev": "end", "enc": 10},
                {"ev": "enc", "enc": 20, "cb": 1, "kind": "compute", "concurrent": 1, "mtl4": 1}, *qb2, op(20, 1),
                {"ev": "end", "enc": 20}, {"ev": "commit", "cb": 1, "q": 100}]

    assert _m4_check(exe, tmp_path, "qb_same_none", same_cb_qb([], [])) == (
        "u", ["u", "cross-encoder-mtl4", "definite"])
    assert _m4_check(exe, tmp_path, "qb_same_cons", same_cb_qb([], [
        {"ev": "q_barrier", "enc": 20, "cb": 1, "kind": "consumer", "after": _M4_DISP, "before": _M4_DISP, "vis": 1}]))[0] == "o"
    assert _m4_check(exe, tmp_path, "qb_same_prod", same_cb_qb([
        {"ev": "q_barrier", "enc": 10, "cb": 1, "kind": "producer", "after": _M4_DISP, "before": _M4_DISP, "vis": 1}], []))[0] == "o"
    assert _m4_check(exe, tmp_path, "qb_same_vis0", same_cb_qb([], [
        {"ev": "q_barrier", "enc": 20, "cb": 1, "kind": "consumer", "after": _M4_DISP, "before": _M4_DISP, "vis": 0}])) == (
        "u", ["u", "cross-encoder-mtl4", "suspect"])

    # Across CBs on same queue
    cross_cons = no_track_cb[:9] + [
        {"ev": "q_barrier", "enc": 20, "cb": 2, "kind": "consumer", "after": _M4_DISP, "before": _M4_DISP, "vis": 1}
    ] + no_track_cb[9:]
    assert _m4_check(exe, tmp_path, "qb_cross_cons", cross_cons)[0] == "o"
    cross_prod = no_track_cb[:5] + [
        {"ev": "q_barrier", "enc": 10, "cb": 1, "kind": "producer", "after": _M4_DISP, "before": _M4_DISP, "vis": 1}
    ] + no_track_cb[5:]
    assert _m4_check(exe, tmp_path, "qb_cross_prod", cross_prod)[0] == "o"

    # 4. Metal 4 fences
    fence_ok = same_cb_qb([{"ev": "fence_update", "enc": 10, "fence": 5, "stages": _M4_DISP}],
                          [{"ev": "fence_wait", "enc": 20, "fence": 5, "stages": _M4_DISP}])
    assert _m4_check(exe, tmp_path, "fence_ok", fence_ok)[0] == "o"
    fence_wrong_stage = same_cb_qb([{"ev": "fence_update", "enc": 10, "fence": 5, "stages": 1}],
                                   [{"ev": "fence_wait", "enc": 20, "fence": 5, "stages": _M4_DISP}])
    assert _m4_check(exe, tmp_path, "fence_stage", fence_wrong_stage)[0] == "u"

    # 5. Metal 4 queue events: q1.signalEvent -> q2.waitForEvent, and host waitUntilSignaledValue
    q_ev_gpu = [tracked, {"ev": "mtl4", "q": 100}, {"ev": "mtl4", "q": 200},
                {"ev": "cb", "cb": 1, "q": 0, "unretained": 1, "mtl4": 1},
                {"ev": "enc", "enc": 10, "cb": 1, "kind": "compute", "concurrent": 1, "mtl4": 1}, op(10, 1),
                {"ev": "end", "enc": 10}, {"ev": "commit", "cb": 1, "q": 100},
                {"ev": "q_signal", "q": 100, "event": 7, "value": 1},
                {"ev": "q_wait", "q": 200, "event": 7, "value": 1},
                {"ev": "cb", "cb": 2, "q": 0, "unretained": 1, "mtl4": 1},
                {"ev": "enc", "enc": 20, "cb": 2, "kind": "compute", "concurrent": 1, "mtl4": 1}, op(20, 2),
                {"ev": "end", "enc": 20}, {"ev": "commit", "cb": 2, "q": 200}]
    assert _m4_check(exe, tmp_path, "q_ev_gpu", q_ev_gpu)[0] == "o"

    q_ev_host = [tracked, {"ev": "mtl4", "q": 100}, {"ev": "mtl4", "q": 200},
                 {"ev": "cb", "cb": 1, "q": 0, "unretained": 1, "mtl4": 1},
                 {"ev": "enc", "enc": 10, "cb": 1, "kind": "compute", "concurrent": 1, "mtl4": 1}, op(10, 1),
                 {"ev": "end", "enc": 10}, {"ev": "commit", "cb": 1, "q": 100},
                 {"ev": "q_signal", "q": 100, "event": 7, "value": 1},
                 {"ev": "host_event", "event": 7, "value": 1},
                 {"ev": "cb", "cb": 2, "q": 0, "unretained": 1, "mtl4": 1},
                 {"ev": "enc", "enc": 20, "cb": 2, "kind": "compute", "concurrent": 1, "mtl4": 1}, op(20, 2),
                 {"ev": "end", "enc": 20}, {"ev": "commit", "cb": 2, "q": 200}]
    assert _m4_check(exe, tmp_path, "q_ev_host", q_ev_host)[0] == "o"

    # 6. Cross-queue Metal 4 without event (even on tracked buffer) is DEFINITE ("cross-queue")
    q2_none = [tracked, {"ev": "mtl4", "q": 100}, {"ev": "mtl4", "q": 200},
               {"ev": "cb", "cb": 1, "q": 0, "unretained": 1, "mtl4": 1},
               {"ev": "enc", "enc": 10, "cb": 1, "kind": "compute", "concurrent": 1, "mtl4": 1}, op(10, 1),
               {"ev": "end", "enc": 10}, {"ev": "commit", "cb": 1, "q": 100},
               {"ev": "cb", "cb": 2, "q": 0, "unretained": 1, "mtl4": 1},
               {"ev": "enc", "enc": 20, "cb": 2, "kind": "compute", "concurrent": 1, "mtl4": 1}, op(20, 2),
               {"ev": "end", "enc": 20}, {"ev": "commit", "cb": 2, "q": 200}]
    assert _m4_check(exe, tmp_path, "q2_none", q2_none) == ("u", ["u", "cross-queue", "definite"])

    # 7. Unmeasured Metal 4 cases stay SUSPECT: mixed Metal 3/4, Metal 4 blit, Metal 4 ICB
    mixed_m3_m4 = [{"ev": "buffer", "uid": 9, "hazard": "untracked"}, {"ev": "mtl4", "q": 200},
                   {"ev": "cb", "cb": 1, "q": 100, "unretained": 0},
                   {"ev": "enc", "enc": 10, "cb": 1, "kind": "compute", "concurrent": 0}, op(10, 1),
                   {"ev": "end", "enc": 10}, {"ev": "commit", "cb": 1},
                   {"ev": "cb", "cb": 2, "q": 0, "unretained": 1, "mtl4": 1},
                   {"ev": "enc", "enc": 20, "cb": 2, "kind": "compute", "concurrent": 1, "mtl4": 1}, op(20, 2),
                   {"ev": "end", "enc": 20}, {"ev": "commit", "cb": 2, "q": 200}]
    assert _m4_check(exe, tmp_path, "mixed_m3_m4", mixed_m3_m4) == ("u", ["u", "cross-queue", "suspect"])

    # Metal 4 blit and ICB in ctx stay SUSPECT
    p_blit = tmp_path / "m4_blit.events.jsonl"
    p_blit.write_text("".join(json.dumps(dict(e, pid=1, n=i)) + "\n" for i, e in enumerate(no_track_cb)))
    (tb,) = hazard.load_traces(p_blit).values()
    mw = lambda op_, u_: True  # noqa: E731
    a, b = tb.ops[0], tb.ops[-1]
    u = next(iter(a.bufs))
    for ctx_extra in ({"blits": [b.n], "icb": []}, {"blits": [], "icb": [a.n]}):
        q = {"trace": trace_rows(tb, mw, {}),
             "ctx": {**ctx_extra, "mtl4": True, "efault": False},
             "order": [[a.n, b.n, u]], "race": [[a.n, b.n, u, [_M4_BYTE]]]}
        (ans,) = _ask(exe, [q])
        assert ans["race"][0] == ["u", "cross-command-buffer", "suspect"]
