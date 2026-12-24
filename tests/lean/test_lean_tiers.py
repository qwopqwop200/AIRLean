"""Lean decides the tiers: every CONFIRMED/DEFINITE is decided by a Lean
checker, or is SUSPECT with details.lean = "no checker: ..." (findings.LEAN, findings.guard_tiers);
CONFIRMED from GPU observations alone: airlean/lean/observed.py. The site table below pins every
place in airlean/ that names the CONFIRMED or DEFINITE tier outside a comparison: a new one
fails until it is classified here, as a tier a Lean checker decides or as a site that only
reads tiers."""
import ast
import collections

from airlean.dispatch import CONFIRMED, DEFINITE, SUSPECT, Finding
from airlean.engine import findings as FD
from airlean.paths import REPO

GUARD = "findings.guard_tiers: the Lean decider of its source (findings.LEAN)"
FUZZ = "fuzz record: leanfuzz.decide (value findings) or observed.check (errors, crashes, relations, rows, probes)"
READ = "reads, counts or prints tiers; sets none"
LEAN = "the tier is a Lean checker's answer"

# "file:function" -> (sites, how Lean decides the tier it sets, or READ)
SITES = {
    "airlean/__init__.py:None": (4, READ),
    "airlean/air/lint.py:float_cas_compare": (1, LEAN),     # verdictcheck lint's findings (findings_sound)
    "airlean/air/matrix.py:to_findings": (1, LEAN),         # verdictcheck build-fail's tier answer
    "airlean/analyze.py:confirm_by_fill": (2, GUARD),          # replayed: verify.lean_replay
    "airlean/analyze.py:triage_suspects": (1, GUARD),
    "airlean/hazard/apicheck.py:_concurrency": (1, LEAN),
    "airlean/hazard/apicheck.py:_lifetime": (1, LEAN),
    "airlean/hazard/apicheck.py:_validation": (1, LEAN),
    "airlean/hazard/apicheck.py:promote_residency": (1, GUARD),
    "airlean/dev/bench.py:judge_findings": (2, READ),
    "airlean/dev/bench.py:run_boundary": (1, READ),
    "airlean/dev/bench.py:run_fuzz": (1, READ),
    "airlean/dev/bench.py:run_ggml_audit": (3, READ),
    "airlean/dev/bench.py:run_large": (1, "observed.decide (large-tensor)"),
    "airlean/dev/bench.py:run_large_stride": (1, READ),
    "airlean/dev/bench.py:run_sentinel_variant": (1, READ),
    "airlean/dev/bench.py:run_target": (2, READ),
    "airlean/checks/buildfail.py:findings": (1, LEAN),
    "airlean/checks/kernel.py:batch_to_findings_doc": (2, READ),
    "airlean/cli/parser.py:_tiers": (2, READ),
    "airlean/cli/formatting.py:write_report": (2, READ),
    "airlean/gpu/diffexec.py:_misaligned_finding": (1, GUARD),
    "airlean/gpu/diffexec.py:_compare": (2, LEAN),                 # verdictcheck's stage_d answer
    "airlean/gpu/diffexec.py:diff_dispatch": (3, GUARD),           # tiers from verdictcheck: stage D
    "airlean/gpu/diffexec.py:main": (1, READ),
    "airlean/gpu/diffexec.py:prog": (1, READ),
    "airlean/dispatch.py:None": (8, READ),
    "airlean/errors.py:None": (2, READ),
    "airlean/engine/findings.py:cap_untested_dict": (1, READ),
    "airlean/fuzz/boundary.py:check_rows": (1, FUZZ),
    "airlean/fuzz/call_order.py:check_pair": (1, FUZZ),
    "airlean/fuzz/cross_framework.py:adjudicate_3way": (1, LEAN),
    "airlean/fuzz/driver.py:crash_triage": (1, FUZZ),
    "airlean/fuzz/driver.py:run_fused_dag": (1, FUZZ),
    "airlean/fuzz/driver.py:run_random_ops": (1, READ),
    "airlean/fuzz/large_stride.py:check_probe": (1, FUZZ),
    "airlean/fuzz/metamorphic.py:run": (1, FUZZ),
    "airlean/fuzz/random_ops.py:judge_violation": (1, LEAN),
    "airlean/fuzz/summary.py:write_summary": (2, READ),
    "airlean/fuzz/triage.py:_error_path": (1, FUZZ),
    "airlean/fuzz/triage.py:run": (2, LEAN),               # verdictcheck's fuzz gate + call-order observed gate
    "airlean/hazard/access.py:decide": (2, LEAN),
    "airlean/hazard/lean.py:None": (4, LEAN),
    "airlean/report/html.py:_counts": (2, READ),
    "airlean/report/html.py:html_report": (2, READ),
    "airlean/report/html.py:markdown_report": (2, READ),
    "airlean/report/lint_report.py:check_report": (6, READ),
    "airlean/report/lint_report.py:extract_ground_truth": (6, READ),
    "airlean/checks/kernelid.py:findings": (1, LEAN),
    "airlean/lean/stageb.py:_finding": (1, GUARD),
    "airlean/lean/stageb.py:monitor_said": (1, READ),           # sets details only: the finder's monitor run
    "airlean/gpu/noninterference.py:check_dispatch_noninterference": (1, LEAN),
    "airlean/gpu/noninterference.py:check_recorded_op": (2, LEAN),
    "airlean/gpu/opcheck.py:findings": (1, LEAN),
    "airlean/report/output.py:None": (2, READ),
    "airlean/report/output.py:summary": (2, READ),
    "airlean/checks/overflow.py:lean_definite": (1, LEAN),        # overflowcheck's `definite` (definite_sound)
    "airlean/checks/prove.py:gpu_replay": (1, READ),    # prove mode's GPU replay of a counterexample, not a finding tier
    # regress --fixed-air: a DEFINITE on the fixed build fails the run; never reported as a bug
    "airlean/engine/pipeline.py:summarize": (2, READ),
    "airlean/pytest_plugin.py:None": (2, READ),
    "airlean/pytest_plugin.py:pytest_terminal_summary": (4, READ),
    "airlean/engine/shard.py:None": (2, READ),
    "airlean/engine/shard.py:merge_json_reports": (4, READ),
    "airlean/record/stream.py:None": (2, READ),
    "airlean/record/stream.py:exit_code": (4, READ),
    "airlean/record/stream.py:to_dict": (1, READ),
    "airlean/targets/ggml_audit/lean_bridge.py:confirm_ggml_finding": (4, LEAN),
    "airlean/targets/ggml_audit/runner.py:audit": (4, "ggml audit: observed.decide (ggml); 'confirmed' is None "
                                                      "when Lean does not confirm"),
    "airlean/targets/ggml_audit/runner.py:exit_status": (1, READ),
    "airlean/targets/ggml_audit/runner.py:format_summary": (2, READ),
    "airlean/targets/ggml_audit/exact.py:judge_exact": (1, LEAN),
    "airlean/targets/triage.py:triage_case": (2, FUZZ),
    "airlean/checks/abi.py:None": (1, READ),
    "airlean/checks/abi.py:check_struct_abi": (1, LEAN),
    "airlean/checks/const_time.py:verify_const_time": (2, LEAN),
    "airlean/checks/cpu_ref.py:None": (1, READ),
    "airlean/checks/cpu_ref.py:decide_cpu_ref_with_lean": (2, LEAN),
    "airlean/checks/metallib_audit.py:audit_metallib": (4, LEAN),
    "airlean/checks/verify_det.py:verify_determinism": (1, LEAN),
    "airlean/cli/__init__.py:cmd_kernel": (1, READ),
    "airlean/gpu/algo_oracle.py:None": (1, READ),
    "airlean/gpu/algo_oracle.py:_run_checked": (2, LEAN),
}


def tier_sites() -> collections.Counter:
    """"file:function" -> how often it names CONFIRMED/DEFINITE (a name, an attribute or a string
    "confirmed"/"definite" in either case) outside a comparison or an import."""
    out: collections.Counter = collections.Counter()
    for p in sorted((REPO / "airlean").rglob("*.py")):
        tree = ast.parse(p.read_text())
        parent = {c: n for n in ast.walk(tree) for c in ast.iter_child_nodes(n)}
        for n in ast.walk(tree):
            if not ((isinstance(n, ast.Name) and n.id in ("CONFIRMED", "DEFINITE"))
                    or (isinstance(n, ast.Attribute) and n.attr in ("CONFIRMED", "DEFINITE"))
                    or (isinstance(n, ast.Constant) and isinstance(n.value, str)
                        and n.value.lower() in ("confirmed", "definite"))):
                continue
            a, fn, skip = n, None, False
            while a in parent:
                a = parent[a]
                skip |= isinstance(a, (ast.Compare, ast.Import, ast.ImportFrom))
                if fn is None and isinstance(a, (ast.FunctionDef, ast.AsyncFunctionDef)):
                    fn = a.name
            if not skip:
                out[f"{p.relative_to(REPO)}:{fn}"] += 1
    return out


def test_every_tier_site_is_classified():
    got = tier_sites()
    new = {k: v for k, v in got.items() if SITES.get(k, (None,))[0] != v}
    gone = sorted(set(SITES) - set(got))
    assert not new and not gone, (
        f"tier sites changed (classify each in SITES: which Lean checker decides it?): new or "
        f"recounted {new}, gone {gone}")


def test_every_producer_has_a_lean_decider():
    """findings.LEAN names every producer verdictcheck's tier guard knows."""
    from airlean.lean import verdict
    (t,) = verdict.ask([{"op": "tables"}])
    assert set(FD.LEAN) == set(t["rules"])


def F(kind, tier, **det):
    return Finding(kind=kind, tier=tier, kernel="k", message="m", line=3, thread=((0, 0, 0), (1, 0, 0)),
                   other_thread=((0, 0, 0), (2, 0, 0)), details=det)


ORACLE = dict(alloc="buffer(0)", offset=16, size=16, bytes=4)
KEEP = [F("oob-read", DEFINITE, rule="out-of-bounds", lean="verified: replay: thread 1", **ORACLE),
        F("oob-read", CONFIRMED, observed="gpu-validation", inputs_exact=True, **ORACLE),
        F("gpu-interp-mismatch", CONFIRMED, source="diffexec", path="exact"),
        F("api-concurrent-use", DEFINITE, source="api-concurrent"),
        F("float-cas-compare", DEFINITE, source="lint", cmpxchg_line=4, predicate="oeq",
          lean="verified: verdictcheck lint"),
        F("launch-limit", DEFINITE, source="hazard-launch", what="threadgroup-memory", static=70000,
          lean="hazardcheck"),
        F("launch-limit", DEFINITE, source="launch", rule="grid-axis-wrap", grid=[(1 << 26) + 3, 1, 1],
          tpt=[64, 1, 1], threadgroups_executed=3, threadgroups_launched=(1 << 26) + 3)]
DEMOTE = [F("oob-read", DEFINITE, rule="out-of-bounds", **ORACLE),            # not replayed
          F("race", DEFINITE, rule="race-threadgroup"),
          F("float-cas-compare", DEFINITE, source="lint", cmpxchg_line=4, predicate="oeq"),
          F("launch-limit", DEFINITE, source="hazard-launch", what="threadgroup-memory", static=70000)]


def test_lean_gate(monkeypatch):
    monkeypatch.setattr(FD, "violations", lambda fs: [None] * len(fs))
    fs = KEEP + DEMOTE
    stats: dict = {}
    out = FD.guard_tiers(list(fs), stats)
    assert all(f.tier != SUSPECT and f.details["verdict"] == "lean" for f in KEEP)
    assert all(f.tier == SUSPECT and f.details["lean"].startswith("no checker: ") for f in DEMOTE)
    assert stats["lean:no checker"] == len(DEMOTE) and len(out) == len(fs)
    assert sum(v for k, v in stats.items() if k.startswith("lean:no checker:")) == len(DEMOTE)


def test_bench_fixtures_replay_in_lean(monkeypatch, tmp_path):
    """The bench's fixture path replays stage-B findings in Lean as an analysis does: the FFT
    fixture's out-of-bounds read, the sort fixture's race across threadgroups and the int8pack
    fixture's races (simdgroup matrix stores, their products unknown) are verified."""
    from airlean.dev import bench
    monkeypatch.setattr(bench, "SCRATCH", tmp_path)
    for cid, want in (("B-mlx4740/fixture", bench.DETECTED), ("B-mlx4807/fixture", bench.DETECTED),
                      ("B-torch207900/fixture", bench.DETECTED)):
        (case,) = bench.select_cases(bench.registry(), cid)
        assert bench.execute(case, timeout=300, workers=1).status == want, cid


def test_verify_takes_no_python_check(monkeypatch, tmp_path, capsys):
    """`airlean verify`: where Lean cannot check a certificate, no Python re-check decides (the
    former one is a test reference, tests/verify_ref.py)."""
    import json

    from airlean import cli
    from airlean.engine import verify
    monkeypatch.setattr(verify, "lean_check", lambda *a, **kw: ("cannot check", "replay: no model of x"))
    assert not hasattr(verify, "verify")
    p = tmp_path / "c.json"
    p.write_text(json.dumps({"schema": verify.SCHEMA, "finding": {"kind": "oob-read"}}))
    assert cli.main(["verify", str(p)]) == 3
    assert capsys.readouterr().out.endswith("cannot check: oob-read in None (AIR line None): replay: no model of x (Lean)\n")
