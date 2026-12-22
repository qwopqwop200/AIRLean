"""Runtime tier guards (airlean/engine/findings.py): one forged finding per allow-rule
that lacks the rule's evidence, and one that carries it. The preview gate."""
import types

import pytest

from airlean import analyze, cli
from airlean.dispatch import CONFIRMED, DEFINITE, SUSPECT, Finding
from airlean.engine.findings import (
    INVARIANT,
    LEAN,
    TierInvariantError,
    cap_untested,
    gate_preview,
    guard_tiers,
    tier_violation,
)
from airlean.paths import REPO


def F(kind, tier, source=None, origin="", thread=None, other=None, **det):
    if source:
        det["source"] = source
    return Finding(kind=kind, tier=tier, kernel="k", message="m", line=3, thread=thread,
                   other_thread=other, dispatch_origin=origin, details=det)


def LAUNCH(grid, ran, launched, *, rule="grid-axis-wrap"):
    """A grid-axis-wrap finding of a dispatchThreadgroups launch of 64-thread threadgroups."""
    f = F("launch-limit", DEFINITE, "launch", grid=grid, tpt=[64, 1, 1], threadgroups_executed=ran,
          threadgroups_launched=launched, rule=rule)
    f.details["kind"] = "threadgroups"
    return f


GPU_TG = dict(replay={"status": "ok", "ref_stable": True, "differs": 3, "runs": 64})
RACE = dict(relation="concurrent-encoder", directions=["RAW"], bytes=[[0, 4]], op_a="dispatch", seq_a=1,
            op_b="dispatch", seq_b=2, rule="dispatch-race")
T1, T2 = ((0, 0, 0), (0, 0, 0)), ((0, 0, 0), (1, 0, 0))

# (rule, forged finding without the evidence, the same finding with it)
CASES = [
    ("sem: OOB outside its allocation",
     F("oob-read", DEFINITE, alloc="buffer(0)", offset=12, size=16, bytes=4),
     F("oob-read", DEFINITE, alloc="buffer(0)", offset=16, size=16, bytes=4)),
    ("sem: dead allocation",
     F("oob-write", DEFINITE, "sem", offset=0, size=16, bytes=4),
     F("oob-write", DEFINITE, "sem", offset=0, size=16, bytes=4, dead=True)),
    ("sem: modelled pipeline",
     F("uninit-read", DEFINITE, origin="mps (unsupported)"), F("uninit-read", DEFINITE, origin="mps")),
    ("sem: race partner", F("race", DEFINITE, thread=T1, other=T1), F("race", DEFINITE, thread=T1, other=T2)),
    ("hazard-sem: the sem rule", F("race", DEFINITE, "hazard-sem", thread=T1, other=T1),
     F("race", DEFINITE, "hazard-sem", thread=T1, other=T2)),
    ("sem: CONFIRMED by triage",
     F("oob-read", CONFIRMED, observed="gpu-validation", inputs_exact=False),
     F("oob-read", CONFIRMED, observed="gpu-validation", inputs_exact=True)),
    ("sem: CONFIRMED by neighbour fill",
     F("oob-read", CONFIRMED, observed="neighbour-fill", inputs_exact=True, fill={"observed": False}),
     F("oob-read", CONFIRMED, observed="neighbour-fill", inputs_exact=True, fill={"observed": True})),
    ("symb: reproduced by sem",
     F("oob-read", DEFINITE, "symb", witness_tg=[0, 0, 0]),
     F("oob-read", DEFINITE, "symb", witness_tg=[0, 0, 0], symb_condition="i >= n")),
    ("lint: float CAS", F("float-cas-compare", DEFINITE, "lint", predicate="oeq"),
     F("float-cas-compare", DEFINITE, "lint", predicate="oeq", cmpxchg_line=9)),
    ("launch: grid over 2^32-1",
     LAUNCH([4, 1, 1], 1, 4), LAUNCH([(1 << 26) + 3, 1, 1], 3, (1 << 26) + 3)),
    ("launch: requires rule grid-axis-wrap",
     LAUNCH([(1 << 26) + 3, 1, 1], 3, (1 << 26) + 3, rule=None),
     LAUNCH([(1 << 26) + 3, 1, 1], 3, (1 << 26) + 3)),
    ("tensor-op: execution scope differs from the launch",
     F("launch-limit", DEFINITE, "tensor-op", scope_simdgroups=4, launch_simdgroups=4),
     F("launch-limit", DEFINITE, "tensor-op", scope_simdgroups=4, launch_simdgroups=2)),
    ("tensor-op: interpreter finding of a launch with tensor operations",
     F("oob-read", DEFINITE, "tensor-op", alloc="buffer(1)", offset=12, size=16, bytes=4),
     F("oob-read", DEFINITE, "tensor-op", alloc="buffer(1)", offset=16, size=16, bytes=4)),
    ("hazard-launch: threads per threadgroup",
     F("launch-limit", DEFINITE, "hazard-launch", what="threads-per-threadgroup", tpt=[1024, 1, 1],
       max_threads=0, rule="launch-threads"),
     F("launch-limit", DEFINITE, "hazard-launch", what="threads-per-threadgroup", tpt=[512, 2, 2],
       max_threads=0, rule="launch-threads")),
    ("hazard-launch: pipeline limit, CONFIRMED by replay",
     F("launch-limit", CONFIRMED, "hazard-launch", what="threads-per-threadgroup", tpt=[512, 1, 1],
       max_threads=256, replay_skipped=None, rule="launch-threads"),
     F("launch-limit", CONFIRMED, "hazard-launch", what="threads-per-threadgroup", tpt=[512, 1, 1],
       max_threads=256, replay_skipped=True, rule="launch-threads")),
    ("hazard-launch: threadgroup memory over 64 KiB",
     F("launch-limit", DEFINITE, "hazard-launch", what="threadgroup-memory", static=0, dynamic=65536,
       rule="launch-tg-memory"),
     F("launch-limit", DEFINITE, "hazard-launch", what="threadgroup-memory", static=16, dynamic=65536,
       rule="launch-tg-memory")),
    ("hazard-launch: requires concrete rule",
     F("launch-limit", DEFINITE, "hazard-launch", what="threads-per-threadgroup", tpt=[512, 2, 2], max_threads=0),
     F("launch-limit", DEFINITE, "hazard-launch", what="threads-per-threadgroup", tpt=[512, 2, 2],
       max_threads=0, rule="launch-threads")),
    ("hazard: requires concrete rule",
     F("dispatch-race", DEFINITE, "hazard", **{k: v for k, v in RACE.items() if k != "rule"}),
     F("dispatch-race", DEFINITE, "hazard", **RACE)),
    ("hazard: relation observed unordered",
     F("dispatch-race", DEFINITE, "hazard", **dict(RACE, relation="cross-encoder")),
     F("dispatch-race", DEFINITE, "hazard", **RACE)),
    ("hazard: direction observed unordered",
     F("dispatch-race", DEFINITE, "hazard", **dict(RACE, directions=[])),
     F("dispatch-race", DEFINITE, "hazard", **dict(RACE, directions=["WAW", "RAW"]))),
    ("hazard: partner is another operation",
     F("dispatch-race", DEFINITE, "hazard", **dict(RACE, seq_b=1)),
     F("dispatch-race", DEFINITE, "hazard", **dict(RACE, op_b="blit", seq_b=1))),
    ("hazard: CONFIRMED by pair replay",
     F("dispatch-race", CONFIRMED, "hazard", **RACE, replay={"status": "ok", "ref_stable": False, "differs": 3}),
     F("dispatch-race", CONFIRMED, "hazard", **RACE, **GPU_TG)),
    ("hazard-gpu-error: program error code",
     F("gpu-error", CONFIRMED, "hazard-gpu-error", error_code=1, later_ops=2),
     F("gpu-error", CONFIRMED, "hazard-gpu-error", error_code=3, later_ops=2)),
    ("hazard-gpu-error: later work",
     F("gpu-error", CONFIRMED, "hazard-gpu-error", error_code=3, later_ops=0),
     F("gpu-error", CONFIRMED, "hazard-gpu-error", error_code=3, later_ops=1)),
    ("hazard-host: CPU read of a GPU write",
     F("host-race", DEFINITE, "hazard-host", cpu="write", gpu="write", status=3),
     F("host-race", DEFINITE, "hazard-host", cpu="read", gpu="write", status=3)),
    ("hazard-host: in flight",
     F("host-race", DEFINITE, "hazard-host", cpu="read", gpu="write", status=None),
     F("host-race", DEFINITE, "hazard-host", cpu="read", gpu="write", status=2)),
    ("hazard-unwritten: a use of unwritten bytes by another launch",
     F("unwritten-read", DEFINITE, "hazard-unwritten", bytes=[[0, 4]], use="", seq_p=1, seq_q=2),
     F("unwritten-read", DEFINITE, "hazard-unwritten", bytes=[[0, 4]], use="value stored", seq_p=1,
       seq_q=2)),
    ("hazard-unwritten: the reader is not the producer",
     F("unwritten-read", DEFINITE, "hazard-unwritten", bytes=[[0, 4]], use="value stored", seq_p=1,
       seq_q=1),
     F("unwritten-read", DEFINITE, "hazard-unwritten", bytes=[[0, 4]], use="value stored", seq_p=1,
       seq_q=2)),
    ("gpu-validation: exact inputs",
     F("oob-write", CONFIRMED, "gpu-validation", inputs_exact=False, raw=["Invalid store"]),
     F("oob-write", CONFIRMED, "gpu-validation", inputs_exact=True, raw=["Invalid store"])),
    ("gpu-validation: no DEFINITE",
     F("oob-read", DEFINITE, "gpu-validation", inputs_exact=True, raw=["Invalid load"]),
     F("oob-read", CONFIRMED, "gpu-validation", inputs_exact=True, raw=["Invalid load"])),
    ("gpu-validation: stack-overflow exact",
     F("stack-overflow", CONFIRMED, "gpu-validation", inputs_exact=False, raw=["Stack Overflow"]),
     F("stack-overflow", CONFIRMED, "gpu-validation", inputs_exact=True, raw=["Stack Overflow"])),
    ("gpu-validation: tensor alignment misaligned exact",
     F("misaligned", CONFIRMED, "gpu-validation", inputs_exact=True, raw=[]),
     F("misaligned", CONFIRMED, "gpu-validation", inputs_exact=True, raw=["Tensor strides[1]=64 is not aligned"])),
    ("gpu-nondeterminism: differing buffers",
     F("race", CONFIRMED, "gpu-nondeterminism", inputs_exact=True, buffers=[]),
     F("race", CONFIRMED, "gpu-nondeterminism", inputs_exact=True, buffers=[1])),
    ("diffexec: no cap",
     F("gpu-interp-mismatch", CONFIRMED, "diffexec", path="exact", caps=["atomics"]),
     F("gpu-interp-mismatch", CONFIRMED, "diffexec", path="exact", caps=[])),
    ("diffexec: format signature on every element",
     F("gpu-interp-mismatch", CONFIRMED, "diffexec", path="approx", caps=["sampled"], signature=["bf16-as-f16"],
       elements=[{"signature": "bf16-as-f16"}, {"signature": None}]),
     F("gpu-interp-mismatch", CONFIRMED, "diffexec", path="approx", caps=["sampled"], signature=["bf16-as-f16"],
       elements=[{"signature": "bf16-as-f16"}] * 2, n_elements=2)),
    ("diffexec: format signature on two approximate elements",
     F("gpu-interp-mismatch", CONFIRMED, "diffexec", path="approx", caps=[], signature=["bf16-as-f16"],
       elements=[{"signature": "bf16-as-f16"}], n_elements=1),
     F("gpu-interp-mismatch", CONFIRMED, "diffexec", path="exact", caps=["sampled"], signature=["bf16-as-f16"],
       elements=[{"signature": "bf16-as-f16"}], n_elements=1)),
    ("diffexec: merged-load model",
     F("gpu-interp-mismatch", CONFIRMED, "diffexec", path="approx", caps=[], misaligned_models={"confirmed": False}),
     F("gpu-interp-mismatch", CONFIRMED, "diffexec", path="approx", caps=[], misaligned_models={"confirmed": True})),
    ("diffexec: misaligned observed",
     F("misaligned", CONFIRMED, "diffexec", round_to=4),
     F("misaligned", CONFIRMED, "diffexec", round_to=4, observed=True)),
    ("api-lifetime: unretained free, pending, unsynchronised",
     F("use-after-free", DEFINITE, "api-lifetime", how="free", unretained=True, committed=True, status=2,
       signals=True, accessed=True),
     F("use-after-free", DEFINITE, "api-lifetime", how="free", unretained=True, committed=True, status=2,
       accessed=True)),
    ("api-lifetime: a kernel or blit of the command buffer accesses the buffer",
     F("use-after-free", DEFINITE, "api-lifetime", how="free", unretained=True, committed=True, status=2,
       accessed=False),
     F("use-after-free", DEFINITE, "api-lifetime", how="free", unretained=True, committed=True, status=2,
       accessed=True)),
    ("api-concurrent: two threads",
     F("api-concurrent-use", DEFINITE, "api-concurrent", tids=[5, 5]),
     F("api-concurrent-use", DEFINITE, "api-concurrent", tids=[5, 6])),
    ("api-validation: curated message of its kind",
     F("use-after-free", DEFINITE, "api-validation", validation="unused binding in compute encoder"),
     F("use-after-free", DEFINITE, "api-validation", validation="The following Metal object is being destroyed "
       "while still required to be alive by the command buffer 0x1")),
    ("api-validation: missing buffer binding",
     F("use-after-free", DEFINITE, "api-validation",
       validation="Compute Function(k): missing Buffer binding at index 1 for in[0]."),
     F("gpu-validation", DEFINITE, "api-validation",
       validation="Compute Function(k): missing Buffer binding at index 1 for in[0].")),
    ("api-residency: exact address, complete residency information",
     F("non-resident", DEFINITE, "api-residency", exact_address=True),
     F("non-resident", DEFINITE, "api-residency", exact_address=True, residency_complete=True)),
    ("sem: non-resident only SUSPECT",
     F("non-resident", DEFINITE, "sem", exact_address=True), F("non-resident", SUSPECT, "sem")),
    ("precision: SUSPECT only",
     F("precision-loss", DEFINITE, "precision"), F("precision-loss", SUSPECT, "precision")),
    ("live-validation: the first report of the run",
     F("oob-read", CONFIRMED, "live-validation", order=1), F("oob-read", CONFIRMED, "live-validation", order=0)),
    ("non-interference: exact inputs, stable A/B/A/B, fresh repro",
     F("outside-view-read", CONFIRMED, "non-interference", inputs_exact=True, abab_stable=True, fresh="FAILED"),
     F("outside-view-read", CONFIRMED, "non-interference", inputs_exact=True, abab_stable=True, fresh="REPRODUCED")),
    ("layout-replay: exact op, no specials, stable A/B/A/B, fresh repro",
     F("layout-mismatch", CONFIRMED, "layout-replay", exact_op=True, specials=True, abab_stable=True,
       fresh="REPRODUCED"),
     F("layout-mismatch", CONFIRMED, "layout-replay", exact_op=True, specials=False, abab_stable=True,
       fresh="REPRODUCED")),
    ("build-fail: non-Apple and program exited with matching error",
     F("kernel-build-failed", DEFINITE, "build-fail", apple=False, matched_exit=False),
     F("kernel-build-failed", DEFINITE, "build-fail", apple=False, matched_exit=True)),
    ("op-cpu-check: 3/3 GPU, CPU within Lean bound, fuzzcheck confirmed, fresh repro, single dispatch",
     F("numeric", CONFIRMED, "op-cpu-check", reps=3, cpu_within=True, lean_confirmed=False, fresh="REPRODUCED",
       dispatches_in_call=1),
     F("numeric", CONFIRMED, "op-cpu-check", reps=3, cpu_within=True, lean_confirmed=True, fresh="REPRODUCED",
       dispatches_in_call=1)),
    ("op-cpu-check: multi-dispatch bracket capped at SUSPECT",
     F("numeric", CONFIRMED, "op-cpu-check", reps=3, cpu_within=True, lean_confirmed=True, fresh="REPRODUCED",
       dispatches_in_call=2),
     F("numeric", CONFIRMED, "op-cpu-check", reps=3, cpu_within=True, lean_confirmed=True, fresh="REPRODUCED",
       dispatches_in_call=1)),
    ("kernel-identity: eager, unambiguous, single-dispatch bracket",
     F("kernel-identity-mismatch", DEFINITE, "kernel-identity", lazy=True, ambiguous=False, dispatches_in_call=1),
     F("kernel-identity-mismatch", DEFINITE, "kernel-identity", lazy=False, ambiguous=False, dispatches_in_call=1)),
    ("unknown producer", F("numeric", CONFIRMED, "fuzz"), F("numeric", SUSPECT, "fuzz")),
]


@pytest.mark.parametrize("bad,good", [c[1:] for c in CASES], ids=[c[0] for c in CASES])
def test_rule_needs_its_evidence(bad, good):
    assert tier_violation(bad) is not None
    assert tier_violation(good) is None


def test_every_rule_has_a_forged_case():
    sources = {(c[1].details or {}).get("source", "sem") for c in CASES}
    assert set(LEAN) <= sources


def test_every_rule_is_documented():
    doc = (REPO / "docs" / "findings.md").read_text()
    guards = doc.split("## Tier guards", 1)[1].split("\n## ", 1)[0]
    assert [s for s in LEAN if f"`{s}`" not in guards] == []


def test_violation_raises_under_pytest_and_demotes_otherwise():
    bad = CASES[0][1]
    with pytest.raises(TierInvariantError, match="inside its 16-byte allocation"):
        guard_tiers([bad])
    ok = F("race", SUSPECT)
    stats = {}
    out = guard_tiers([ok, bad], stats, strict=False)
    assert ok in out and stats == {INVARIANT: 1}
    (g,) = [f for f in out if f is not ok]
    assert (g.kind, g.tier) == (INVARIANT, SUSPECT)
    assert (g.details["original_kind"], g.details["original_tier"]) == ("oob-read", DEFINITE)
    assert "inside its 16-byte allocation" in g.details["internal_invariant"]
    assert guard_tiers(out, stats, strict=False) == out and stats == {INVARIANT: 1}


def test_guard_runs_at_the_merge_points(monkeypatch, tmp_path):
    forged = F("launch-limit", DEFINITE, "launch", threadgroups_executed=4, threadgroups_launched=4)
    # analyze.analyze_dispatches
    monkeypatch.setattr(analyze, "_sem_parallel", lambda *a, **k: [])
    monkeypatch.setattr(analyze, "summarize", lambda reps: {"counts": {}, "findings": [forged]})
    with pytest.raises(TierInvariantError):
        analyze.analyze_dispatches([], gpu=False)
    # analyze.run_diffexec
    monkeypatch.setattr("airlean.gpu.diffexec.diff_dispatches",
                        lambda *a, **k: [types.SimpleNamespace(status="compared", findings=[forged])])
    res = types.SimpleNamespace(findings=[], stats={})
    with pytest.raises(TierInvariantError):
        analyze.run_diffexec([], analyze.Options(diffexec_max=1, diffexec_time_limit=1), res)
    # the final list of analyze.run_pipeline (hazard.merge_into adds to it unchecked)
    res = analyze.Analysis(findings=[forged])
    monkeypatch.setattr(analyze, "analyze_dispatches", lambda ds, **kw: res)
    with pytest.raises(TierInvariantError):
        analyze.run_pipeline([], None, analyze.Options(gpu=False, hazard=False))


@pytest.mark.parametrize("module", ["cli", "dev.bench", "dev.suite", "dev.regress", "fuzz.sanitize",
                                    "targets.driver", "targets.ggml"])
def test_every_entry_point_runs_the_one_pipeline(module):
    """An entry point that called the stages itself would miss the inter-dispatch
    checks, the Apple cap, the final guard or the recording's gaps."""
    import importlib
    import inspect
    src = inspect.getsource(importlib.import_module(f"airlean.{module}"))
    assert "run_pipeline(" in src and "analyze_dispatches(" not in src


def test_guard_says_lean_decided():
    (f,) = guard_tiers([F("api-concurrent-use", DEFINITE, "api-concurrent", tids=[5, 6])])
    assert f.tier == DEFINITE and f.details["verdict"] == "lean"


def test_api_lifetime_guard_allows_signals_when_committed_after_free():
    """Matches ApiRules.uafTier: a command buffer committed after free is DEFINITE even with signals."""
    base = dict(how="free", unretained=True, committed=True, status=2, accessed=True,
                signals=True, seen_later=True)
    (ok,) = guard_tiers([F("use-after-free", DEFINITE, "api-lifetime", committed_after_free=True, **base)])
    assert ok.tier == DEFINITE
    with pytest.raises(TierInvariantError):
        guard_tiers([F("use-after-free", DEFINITE, "api-lifetime", committed_after_free=False, **base)])


def test_guard_stops_when_lean_cannot_decide(monkeypatch):
    """A request verdictcheck rejects is a tool failure (exit 4), never a Python decision."""
    from airlean.errors import ToolError
    monkeypatch.setattr("airlean.lean.verdict.ask", lambda reqs: [{"error": "bad request"}] * len(reqs))
    with pytest.raises(ToolError, match="verdictcheck cannot decide the tier guard: bad request"):
        guard_tiers([F("race", DEFINITE)], strict=False)


def test_preview_gate_by_rule():
    """WAR/WAW-only dispatch races (rule dispatch-race-war-waw) are preview; RAW ones are not."""
    war = F("dispatch-race", DEFINITE, "hazard", rule="dispatch-race-war-waw")
    raw = F("dispatch-race", DEFINITE, "hazard", rule="dispatch-race")
    gate_preview([war, raw])
    assert (war.tier, war.details["preview_tier"], raw.tier) == (SUSPECT, DEFINITE, DEFINITE)


@pytest.mark.parametrize("flag", [False, True])
def test_preview_gate(monkeypatch, flag):
    """A preview producer (api-concurrent) gives at most SUSPECT unless --preview; others are
    untouched."""
    new = F("api-concurrent-use", DEFINITE, "api-concurrent", tids=[5, 6])
    old = F("float-cas-compare", DEFINITE, "lint", cmpxchg_line=4, predicate="oeq",
            lean="verified: verdictcheck lint")
    monkeypatch.setattr(analyze, "analyze_dispatches", lambda ds, **kw: analyze.Analysis(findings=[new, old]))
    from forged import allow_forged
    allow_forged(monkeypatch)
    a = cli.build_parser().parse_args(["analyze", "r.jsonl", "--no-gpu"] + ["--preview"] * flag)
    res = analyze.run_pipeline([], None, cli.pipeline_options(a))
    got = {f.kind: (f.tier, f.details.get("preview"), f.details.get("preview_tier")) for f in res.findings}
    assert got == {"api-concurrent-use": (DEFINITE, True, None) if flag else (SUSPECT, True, DEFINITE),
                   "float-cas-compare": (DEFINITE, None, None)}


@pytest.mark.parametrize("flag", [False, True])
def test_preview_gate_of_a_promotion(monkeypatch, flag):
    """A finding a preview checker promoted (neighbour fill) falls back to the tier it had."""
    filled = F("oob-read", CONFIRMED, observed="neighbour-fill", inputs_exact=True,
               fill={"observed": True}, promoted_from=DEFINITE, offset=16, size=16, bytes=4,
               rule="out-of-bounds", lean="verified: replay: thread 1", thread=((0, 0, 0), (1, 0, 0)))
    monkeypatch.setattr(analyze, "analyze_dispatches", lambda ds, **kw: analyze.Analysis(findings=[filled]))
    from forged import allow_forged
    allow_forged(monkeypatch)
    a = cli.build_parser().parse_args(["analyze", "r.jsonl", "--no-gpu"] + ["--preview"] * flag)
    (f,) = analyze.run_pipeline([], None, cli.pipeline_options(a)).findings
    assert (f.tier, f.details.get("preview_tier")) == ((CONFIRMED, None) if flag else (DEFINITE, CONFIRMED))


def test_preview_gate_without_a_tier_to_fall_back_to():
    """A promotion that kept no tier (promoted_from missing, None or not a tier) falls back to
    SUSPECT, not to the value."""
    fs = [F("oob-read", CONFIRMED, observed="neighbour-fill", promoted_from=p) for p in (None, "", "x")]
    gate_preview(fs)
    assert [f.tier for f in fs] == [SUSPECT] * 3


def test_preview_producer_stays_suspect_after_a_preview_promotion():
    """promoted_from is the floor only when the promotion is the one preview part: a finding a
    preview producer made is SUSPECT without --preview whatever promoted it."""
    f = F("oob-read", CONFIRMED, "hazard-sem", observed="neighbour-fill", promoted_from=DEFINITE)
    gate_preview([f])
    assert (f.tier, f.details["preview_tier"]) == (SUSPECT, CONFIRMED)


def test_tensor_op_graduated_out_of_preview():
    """tensor-op findings are no longer preview-gated after graduation."""
    f = F("launch-limit", DEFINITE, "tensor-op", scope_simdgroups=4, launch_simdgroups=2)
    gate_preview([f], preview=False)
    assert f.tier == DEFINITE and "preview" not in f.details


def test_preview_table_matches_docs_and_current_version_scheme():
    """Every previewTable entry uses the 0.1.0 public version scheme and appears in docs/findings.md
    with an explicit review target."""
    import re

    from airlean.lean import verdict
    preview = verdict.ask([{"op": "tables"}])[0]["preview"]
    assert preview and all(v == "0.1.0" for v in preview.values())
    text = (REPO / "docs" / "findings.md").read_text()
    part = text[text.index("| Entry | Since | Review target | What |"):]
    part = part[:part.index("\n## ", 1)]
    documented = {}
    for entries, since, target in re.findall(
        r"^\| ([^|]+) \| ([0-9]+\.[0-9]+\.[0-9]+) \| ([0-9]+\.[0-9]+\.[0-9]+) \|", part, re.M
    ):
        for name in re.findall(r"`([\w-]+)`", entries):
            documented[name] = (since, target)
    assert set(documented) == set(preview)
    assert all(since == preview[k] and target == "1.1.0" for k, (since, target) in documented.items())


def test_untested_hardware_caps_measured_rules_only(monkeypatch, tmp_path):
    """On a build outside Lean's testedBuilds, CONFIRMED/DEFINITE findings resting on MEASURED
    rules become SUSPECT while spec-only rules stay at their tier."""
    from airlean.tools import doctor
    launch = LAUNCH([(1 << 26) + 3, 1, 1], 3, (1 << 26) + 3)
    launch.details["rule"] = "grid-axis-wrap"
    measured = [
        F("dispatch-race", DEFINITE, "hazard", **RACE, lean="hazardcheck"),
        launch,
        F("gpu-interp-mismatch", CONFIRMED, "diffexec", rule="format-signature", inputs_exact=True,
          signatures=["half-bits-in-bfloat"]),
        F("race", DEFINITE, "sem", thread=T1, other=T2, rule="race-relaxed-flag", lean="verified: replay"),
        F("gpu-interp-mismatch", CONFIRMED, "diffexec", rule="gpu-interp-mismatch", path="exact", caps=[]),
        F("gpu-interp-mismatch", CONFIRMED, "diffexec", rule="misaligned-merged-load", path="approx", caps=[]),
        F("numeric", CONFIRMED, "fuzz", lean="fuzzcheck"),
        F("numeric", CONFIRMED, "op-cpu-check", reps=3, cpu_within=True, lean_confirmed=True, fresh="REPRODUCED",
          dispatches_in_call=1),
        F("oob-read", DEFINITE, "sem", thread=T1, rule="out-of-bounds", offset=16, size=16, bytes=4,
          math_tables=True, lean="verified: replay"),
    ]
    spec = [
        F("oob-read", DEFINITE, "sem", thread=T1, rule="out-of-bounds", offset=16, size=16, bytes=4,
          lean="verified: replay"),
        F("gpu-error", CONFIRMED, "hazard-gpu-error", rule="gpu-error", cb=1, code=3,
          lean="hazardcheck"),
    ]
    from airlean.hw import registry
    tested = next(p.build_key for p in registry.load_profiles() if p.is_full)
    fam, macos, os_build, chip = tested
    cap_untested(measured + spec, build=tested)
    want_tiers = [DEFINITE, DEFINITE, CONFIRMED, DEFINITE, CONFIRMED, CONFIRMED, CONFIRMED, CONFIRMED, DEFINITE]
    assert [f.tier for f in measured] == want_tiers
    assert all("untested_hardware" not in f.details for f in measured + spec)
    cap_untested(measured + spec, build=(fam.lower(), f"{macos}.1", os_build.lower(), chip))
    assert [f.tier for f in measured] == want_tiers

    # Different OS build or chip on the same family/macOS minor caps MEASURED rules.
    diff_build = [F("dispatch-race", DEFINITE, "hazard", **RACE, lean="hazardcheck")]
    cap_untested(diff_build, build=(fam, macos, f"{os_build}X", chip))
    assert diff_build[0].tier == SUSPECT and diff_build[0].details["untested_hardware"] is True
    diff_chip = [F("dispatch-race", DEFINITE, "hazard", **RACE, lean="hazardcheck")]
    cap_untested(diff_chip, build=(fam, macos, os_build, f"{chip} Ultra"))
    assert diff_chip[0].tier == SUSPECT and diff_chip[0].details["untested_hardware"] is True

    cap_untested(measured + spec, build=("Apple8", "26.1", "25A100", "Apple M2"))
    assert [f.tier for f in measured] == [SUSPECT] * len(measured)
    assert [f.details["untested_tier"] for f in measured] == want_tiers
    assert all(f.details["untested_hardware"] is True for f in measured)
    assert [f.tier for f in spec] == [DEFINITE, CONFIRMED]
    assert all("untested_hardware" not in f.details for f in spec)

    # End-to-end through run_pipeline using recorded env in meta.jsonl even on a tested host
    rec = tmp_path / "r.jsonl"
    rec.write_text("")
    rec.with_suffix(".jsonl.meta.jsonl").write_text(
        '{"phase":"start","pid":1,"epoch":1,"env":{"gpu_family":"apple8","macos":"26.1","macos_build":"25A100","gpu":"Apple M2"}}\n')
    m_race = F("dispatch-race", DEFINITE, "hazard", rule="dispatch-race", relation="concurrent-encoder",
               directions=["RAW"], bytes=4, seq_a=0, seq_b=1, lean="hazardcheck")
    s_oob = F("oob-read", DEFINITE, "sem", rule="out-of-bounds", offset=16, size=16, bytes=4,
              lean="verified: replay", thread=((0, 0, 0), (0, 0, 0)))
    monkeypatch.setattr(doctor, "current_build", lambda: tested)
    monkeypatch.setattr(analyze, "analyze_dispatches", lambda ds, **kw: analyze.Analysis(findings=[m_race, s_oob]))
    from forged import allow_forged
    allow_forged(monkeypatch)
    res = analyze.run_pipeline([], str(rec), analyze.Options(gpu=False, hazard=False))
    by_kind = {f.kind: f for f in res.findings}
    assert by_kind["dispatch-race"].tier == SUSPECT
    assert by_kind["dispatch-race"].details["untested_hardware"] is True
    assert by_kind["oob-read"].tier == DEFINITE


# --------------------------------------------------------------------------- known bugs

def test_version_ranges_of_branch_releases():
    """A fix on PyTorch main after 2.15.0 is in 2.16.0, not in a 2.15.x patch
    release from release/2.15; MLX releases from main."""
    from airlean.engine.findings import affected, first_fixed
    assert first_fixed("torch", "2.15.0") == "2.16.0" and first_fixed("mlx", "0.32.5") == "0.32.6"
    fixed = ("2.16.0",)
    assert affected("2.15.1", fixed) is True and affected("2.15.0a0+git1", fixed) is True
    assert affected("2.16.0", fixed) is False and affected("2.17.0.dev20261209", fixed) is False
    assert affected("2.15.2", ("2.15.2", "2.16.0")) is False      # a backport
    assert affected("2.15.0rc10", ("2.15.2",)) is True             # 2.15.0, not 2.15.10
    assert affected("0.33.0.dev20261210+b38ebf4", ("0.32.6",)) is False
    assert affected(None, fixed) is None and affected("2.15.1", ()) is True
    from airlean.fuzz.triage import KNOWN_BUGS as FUZZ
    from airlean.fuzz.triage import _version_ok
    n11 = next(kb for kb in FUZZ if kb.id == "N11")
    assert _version_ok(n11, "2.15.1") and not _version_ok(n11, "2.17.0.dev20261209")


def _labelled(kind, kernel, owner, message="m", **det):
    from airlean.engine.findings import label_known
    f = Finding(kind=kind, tier=DEFINITE, kernel=kernel, message=message, details=dict(det, owner=owner))
    label_known([f], macos="27.2")
    return [(h["id"], h["version"]) for h in f.details.get("known_bugs", ())]


def test_known_bug_labels():
    fft = ("oob-write", "rader_fft_mem_256_float2_float2")
    assert _labelled(*fft, "library mlx 0.32.4") == [("mlx#4740", "0.32.4")]
    assert _labelled(*fft, "library mlx 0.33.0") == []                  # fixed
    assert _labelled(*fft, "unknown") == [("mlx#4740", None)]           # version not recorded
    assert _labelled(*fft, "library /x/site-packages/mlx/lib/mlx.metallib") == [("mlx#4740", None)]
    assert _labelled(*fft, "your kernel (mx.fast.metal_kernel)") == []
    assert _labelled(*fft, "library torch 2.15.0") == []
    assert _labelled(*fft, "library /x/site-packages/torch/lib/k.metallib") == []
    assert _labelled(*fft, "metallib /opt/mlx/build/mlx.metallib") == [("mlx#4740", None)]
    assert _labelled(*fft, "metallib /opt/app/kernels.metallib") == []     # not MLX's library
    # torch.mps.compile_shader: your source, or PyTorch's or ggml's; never MLX's (MLX JIT says so)
    assert _labelled("oob-write", "layer_norm_fwd", "runtime-compiled source") == []
    assert _labelled("oob-write", "layer_norm_fwd", "generated code (MLX JIT)") == [("mlx#4772", None)]
    # a metallib passed as data is PyTorch's way; MLX loads mlx.metallib from a file
    assert _labelled("oob-write", "layer_norm_backward_affine_tiled_float_float",
                     "library loaded from memory (owner not recorded)") == []
    conv = ("oob-read", "implicit_gemm_conv_2d_float32_bm64")
    assert [i for i, _ in _labelled(*conv, "library mlx 0.32.4")] == ["mlx#4653", "mlx#4750", "mlx#5079"]
    dw = ("oob-read", "depthwise_conv_1d_float32")
    assert _labelled(*dw, "library mlx 0.32.5") == [("mlx#4962", "0.32.5")]
    assert _labelled(*dw, "library mlx 0.33.0") == []                   # fixed after 0.32.5
    red = ("inactive-lane-read", "sum_reduction_bool_long")
    assert _labelled(*red, "library loaded from memory (owner not recorded)") == [("pytorch#207536", None)]
    assert _labelled(*red, "library torch 2.17.0.dev20261209") == []      # fixed
    # the same c10::metal 64-bit simd_sum inlined into Inductor's kernels (threadgroup_sum<long>)
    sh = "air.simd_shuffle_and_fill_down.s.v2i32 reads from an inactive SIMD lane; the resulting value is used"
    ind = ("inactive-lane-read", "generated_kernel_4", "generated code (torch.compile)")
    assert _labelled(*ind, message=sh) == [("pytorch#207536", None)]
    assert _labelled(*ind, message=sh.replace("v2i32", "i32")) == []      # a 32-bit shuffle
    assert _labelled(*ind[:2], "generated code (MLX JIT)", message=sh) == []
    i8 = ("race", "large_m_int8pack_mm_half")
    assert _labelled(*i8, "library loaded from memory (owner not recorded)") == [("pytorch#207900", None)]
    assert _labelled(*i8, "library torch 2.17.0.dev20261209") == []
    mlx = "library mlx 0.32.5"
    for k in ("nvfp4_qmm_t_float_gs_16_b_4_hgs_0_alN_1_batch_0_bm_32_bn_32",
              "nvfp4_qmm_n_float16_t_gs_16_b_4_hgs_0_alN_0_batch_0_bm_32_bn_32"):
        msg = "read of 1 byte at offset 64 of buffer(1) 'scales', size 64"
        assert _labelled("oob-read", k, mlx, message=msg) == [("N81", "0.32.5")]
    # float16 / bfloat16 qmm_t use Fp4HalfLoader, which checks columns
    assert _labelled("oob-read", "nvfp4_qmm_t_float16_t_gs_16_b_4_hgs_0_alN_1_batch_0_bm_32_bn_32", mlx,
                     source="gpu-validation") == []
    # the gather kernels share the loader; gather_qmm_t stages bfloat16 as bfloat16 (no Fp4HalfLoader)
    # and gather_qmm_rhs uses the column-blind loader for every dtype
    for k in ("nvfp4_gather_qmm_t_bfloat16_t_gs_16_b_4_hgs_0_alN_1_batch_0_bm_32_bn_32",
              "nvfp4_gather_qmm_n_float16_t_gs_16_b_4_hgs_0_alN_0_batch_0_bm_32_bn_32",
              "nvfp4_gather_qmm_rhs_float16_t_gs_16_b_4_hgs_1_t_1_align_N_t_align_K_n"):
        assert _labelled("oob-read", k, mlx, source="gpu-validation") == [("N81", "0.32.5")]
        assert _labelled("oob-read", k, mlx, message="read of 2 bytes at offset 64 of buffer(3) 'x', size 64") == []
    assert _labelled("oob-read", "nvfp4_gather_qmm_t_float16_t_gs_16_b_4_hgs_0_alN_1_batch_0_bm_32_bn_32", mlx,
                     source="gpu-validation") == []


def test_bug_folder_entry_matches_by_address_argument(tmp_path, monkeypatch):
    """A bug folder's known_bugs.json entry (airlean/engine/bugdb.py) with an `address_arg` condition
    labels a finding whose address names that argument, also when two arguments are one
    MTLBuffer, or an address that is no buffer's; not one that names another argument."""
    import json
    (tmp_path / "X1").mkdir()
    (tmp_path / "X1" / "known_bugs.json").write_text(json.dumps([{
        "id": "X1", "lib": "mlx", "kernels": ["synthetic_gemm_*"], "kinds": ["oob-read"], "title": "t",
        "upstream": "u", "order": 1, "when": {"address_arg": "buffer(2)"}}]))
    monkeypatch.setenv("AIRLEAN_PRIVATE_BUGS", str(tmp_path))
    from airlean.engine.findings import label_known
    fs = [Finding(kind="oob-read", tier=DEFINITE, kernel="synthetic_gemm_f32", message="m", address=a,
                  details={"owner": "library mlx 0.32.5"})
          for a in ("buffer(2) 'C' (size 64) +64 [4 bytes]", "buffer(1) 'B' = buffer(2) 'C' (size 256) +256 [4 bytes]",
                    "device 0x10", "buffer(1) 'B' (size 64) +64 [4 bytes]")]
    label_known(fs)
    assert [[h["id"] for h in f.details.get("known_bugs", ())] for f in fs] == [["X1"], ["X1"], ["X1"], []]
    assert all(f.tier == DEFINITE for f in fs)          # a label only


def test_known_bug_line_in_the_report():
    f = Finding(kind="oob-write", tier=DEFINITE, kernel="rader_fft_mem_256_float2_float2", message="m",
                details={"owner": "unknown"})
    from airlean.engine.findings import label_known
    label_known([f])
    lines = cli.format_group([f])
    assert lines[1].startswith("  known bug: mlx#4740 (") and "version not recorded" in lines[1]
    assert f.tier == DEFINITE


@pytest.mark.parametrize("kernel", ["index_put_64bit", "scatter_set_dense_float_long",
                                    "scatter_set_dense_value_float_long", "index_copy_dense_float_long_32"])
def test_documented_behaviour_label(kernel):
    """torch 2.15 `index_put_` (accumulate=False), `scatter_` and `index_copy_` with duplicate
    indices: a true write/write race the PyTorch documentation allows (which write wins is
    unspecified). The finding stays DEFINITE; its line says so and the advice is to fix the
    call, not to report a PyTorch bug. The deterministic and accumulating kernels get no label."""
    from airlean.engine.findings import label_known
    f = Finding(kind="race", tier=DEFINITE, kernel=kernel, message="m",
                details={"owner": "library torch 2.15.0"})
    label_known([f])
    lines = cli.format_group([f])
    assert lines[1].startswith("  documented behaviour: torch (duplicate indices")
    assert "report it upstream" not in lines[-1] and "change the call" in lines[-1]
    assert f.tier == DEFINITE
    for other in ("index_put_serial_64bit", "index_put_accumulate_long"):
        assert _labelled("race", other, "library torch 2.15.0") == []
