"""Benchmark registry consistency and result aggregation (airlean/dev/bench.py). No GPU needed; the
`slow` end-to-end test runs one fixture case through stage B."""
from __future__ import annotations

import json
import re
from pathlib import Path

import pytest

from airlean.dev import bench

REPO = Path(__file__).resolve().parents[2]


def _ledger_ids(section: str) -> list:
    text = (REPO / "BUGS.md").read_text()
    sec = text.split(f"\n## {section}.", 1)[1].split("\n## ", 1)[0]
    return [m.group(1) for m in re.finditer(r"^\| ([A-Z][\w-]*) \|", sec, re.M)]


def test_every_section_a_bug_has_a_case():
    ids = _ledger_ids("A")
    assert "K1" in ids and "O1" in ids
    covered = {c.bug for c in bench.registry()}
    missing = [i for i in ids if i not in covered]
    assert not missing, missing


def test_section_b_ids_name_the_bench_case_when_one_exists():
    ids = _ledger_ids("B")
    assert ids and all(i.startswith("B-") for i in ids) and len(ids) == len(set(ids))
    b_cases = {c.bug for c in bench.registry() if c.section == "B"}
    missing = sorted(b_cases - set(ids))
    assert not missing, f"bench cases with no BUGS.md section B row: {missing}"


def test_case_ids_unique_and_fields_valid():
    cases = bench.registry()
    ids = [c.id for c in cases]
    assert len(ids) == len(set(ids))
    for c in cases:
        assert c.section in ("A", "B", "control"), c.id
        assert c.path in ("fuzz", "san", "fixture", "target", "large", "diffexec", "ggml_audit",
                          "large_stride", "boundary", "sentinel_variant", "none"), c.id
        assert c.input_origin in ("auto", "targeted"), c.id
        if c.control:
            assert c.id.startswith("C-") and c.bug == "" and c.path != "none", c.id
        else:
            assert c.cls in bench.CLASSES, c.id
            assert c.bug, c.id
        if c.path == "none":
            assert c.reason, f"{c.id}: a case without a detection path must say why"
        else:
            assert c.venv in bench.VENVS, c.id


def test_ggml_audit_cases_share_one_run_and_name_audit_signatures():
    from airlean.targets.ggml_audit.known import KNOWN_IDS
    audit = [c for c in bench.registry() if c.path == "ggml_audit"]
    (diag,) = [c for c in audit if c.bug == "B-ggml34211"]
    assert diag.params["known"] == "DIAG" and "DIAG" in KNOWN_IDS
    ops = audit[0].params["ops"].split(",")
    assert "DIAG" in ops and len(ops) == len(set(ops))
    for c in audit:
        assert c.params["ops"] == audit[0].params["ops"], c.id     # one shared audit run
        assert c.params.get("known") in KNOWN_IDS or c.params.get("op") in ops, c.id


def test_fuzz_cases_name_registered_ops_and_known_signatures():
    from airlean.fuzz.ops import registry
    from airlean.fuzz.triage import KNOWN_BUGS
    reg = registry()
    known = {kb.id for kb in KNOWN_BUGS}
    for c in bench.registry():
        if c.path != "fuzz":
            continue
        lib = "mlx" if c.venv.startswith("mlx") else "torch"
        for op in c.params["ops"]:
            assert (lib, op) in reg, (c.id, op)
        p = c.params
        assert p["seeds"] or p["search"], c.id
        if p.get("known"):
            assert p["known"] in known, (c.id, p["known"])
        if p.get("attr"):
            assert p["attr"] in bench.ATTRS, c.id


def test_fixture_cases_exist():
    import json
    man = {c["id"]: c for c in json.loads((REPO / "tests/fixtures/regress/manifest.json").read_text())}
    for c in bench.registry():
        if c.path == "fixture":
            assert c.params["fixture"] in man, c.id


def test_large_cases_name_large_tests():
    from airlean.fuzz.large import MLX_TESTS, TORCH_TESTS
    for c in bench.registry():
        if c.path == "large":
            tests = MLX_TESTS if c.params["lib"] == "mlx" else TORCH_TESTS
            assert c.params["test"] in tests, c.id


def test_large_stride_cases_name_probes_with_their_label():
    seen, torch_seen = 0, 0
    for c in bench.registry():
        if c.path != "large_stride":
            continue
        seen += 1
        M = bench._ls_module(c.venv)
        torch_seen += c.venv.startswith("torch")
        for name in c.params["probes"]:
            p = M.PROBE_BY_NAME[name]
            assert M.geometry(p, "trigger").nbytes <= 4.5 * 2 ** 30, (c.id, name)
            # a bug case's probe carries the case's label; a control's probes carry none
            assert M.label(p) == c.params["known"], (c.id, name, M.label(p))
    assert seen and torch_seen


def test_precheck_skips():
    big = bench.Case("X", "X", "A", "memory", "torch215", "large", dict(lib="torch", test="t"), mem_gb=20)
    assert bench.precheck(big, 8).status == bench.SKIP_MEM
    none = bench.Case("Y", "Y", "A", "abort", "", "none", reason="r")
    assert bench.precheck(none, 8).status == bench.SKIP_NONE
    gone = bench.Case("Z", "Z", "A", "abort", "nope", "fuzz", dict(op="x", ops=["x"], seeds=[1]))
    bench.VENVS["nope"] = "/nonexistent/python"
    try:
        assert bench.precheck(gone, 8).status == bench.SKIP_UNAVAIL
    finally:
        del bench.VENVS["nope"]


def test_judge_findings_requires_confirmed_or_definite_of_the_expected_kind():
    c = bench.Case("X1", "X1", "A", "memory", "mlx0325", "san", dict(kinds=["oob-read"], kernel="gemm"))
    gpu = {"tier": "confirmed", "kind": "oob-read", "kernel": "gemm_nn", "details": {"source": "gpu-validation"}}
    sem = {"tier": "definite", "kind": "oob-read", "kernel": "gemm_nn", "details": {}}
    other = {"tier": "definite", "kind": "race", "kernel": "gemm_nn", "details": {}}
    sus = {"tier": "suspect", "kind": "oob-read", "kernel": "gemm_nn", "details": {}}
    assert bench.judge_findings(c, [gpu, sem], analysed=True)[:3] == (bench.DETECTED, "A+B", "CONFIRMED")
    assert bench.judge_findings(c, [sem], analysed=True)[:3] == (bench.DETECTED, "B", "DEFINITE")
    assert bench.judge_findings(c, [other], analysed=True)[0] == bench.MISSED
    assert bench.judge_findings(c, [sus], analysed=True)[:3] == (bench.SUSPECT_ONLY, "B", "SUSPECT")
    ctl = bench.Case("C-x", "", "control", "", "mlx0324", "san", dict(kinds=[]))
    assert bench.judge_findings(ctl, [sus], analysed=True)[0] == bench.CLEAN
    assert bench.judge_findings(ctl, [sus], analysed=False)[0] == bench.NOT_ANALYSED
    assert bench.judge_findings(ctl, [other], analysed=True)[0] == bench.FP
    # a finding on a control is a false positive even when not everything was analysed
    assert bench.judge_findings(ctl, [other], analysed=False)[0] == bench.FP


def test_all_analysed_needs_every_launch_signature_through_stage_b():
    assert bench._all_analysed({"sem:analyzed": 3})[0]
    assert not bench._all_analysed({})[0]
    assert not bench._all_analysed({"sem:unsupported": 2, "gpu:ok": 2})[0]
    assert not bench._all_analysed({"sem:analyzed": 2, "sem:error": 1})[0]


@pytest.fixture
def scratch(tmp_path, monkeypatch):
    monkeypatch.setattr(bench, "SCRATCH", tmp_path)
    return tmp_path


def test_san_control_with_no_analysed_launch_is_not_clean(scratch, monkeypatch):
    from airlean.record import recorder
    monkeypatch.setattr(recorder, "record", lambda *a, **k: ["d1", "d2"])
    monkeypatch.setattr(bench, "_analyze", lambda ds, w, rec=None: ([], {"sem:unsupported": 2}, [("scan_add", "op x")]))
    ctl = bench.Case("C-x", "", "control", "", "torch291", "san", dict(code="", kinds=[]))
    r = bench.run_san(ctl, 60, 1)
    assert r.status == bench.NOT_ANALYSED and "analysed 0 of 2" in r.detail
    definite = {"tier": "definite", "kind": "race", "kernel": "k", "details": {}}
    monkeypatch.setattr(bench, "_analyze", lambda ds, w, rec=None: ([definite], {"sem:analyzed": 2}, []))
    assert bench.run_san(ctl, 60, 1).status == bench.FP


@pytest.mark.parametrize("rows, tier, status", [
    ([{"case": "a", "status": "ok"}], None, bench.CLEAN),
    ([{"case": "a", "status": "ok"}, {"case": "b", "status": "mismatch"}], "suspect", bench.SUSPECT_ONLY),
    ([{"case": "a", "status": "ok"}, {"case": "b", "status": "mismatch"}], "confirmed", bench.FP),
    ([{"case": "a", "status": "skip"}], None, bench.NOT_ANALYSED),
])
def test_functional_control_is_judged(scratch, monkeypatch, rows, tier, status):
    from airlean.targets import triage as ttriage
    def run(argv, timeout):
        Path(argv[argv.index("--out") + 1]).write_text("".join(json.dumps(x) + "\n" for x in rows))
        return 0, ""
    monkeypatch.setattr(bench, "_run", run)
    if tier is not None:
        monkeypatch.setattr(ttriage, "triage_rows",
                            lambda m, p, bad, **kw: [dict(x, tier=tier) for x in bad])
    ctl = bench.Case("C-f", "", "control", "", "torch215", "target",
                     dict(target="inductor", only="x", mode="functional", kinds=[]))
    assert bench.run_target(ctl, 60, 1).status == status


@pytest.mark.parametrize("evaluated, recs, status", [
    (2, [], bench.CLEAN),
    (1, [], bench.NOT_ANALYSED),
    (0, [{"tier": "confirmed"}], bench.FP),
])
def test_fuzz_control_counts_only_evaluated_cases(scratch, monkeypatch, evaluated, recs, status):
    def run(argv, timeout):
        Path(argv[argv.index("--result-file") + 1]).write_text(
            json.dumps({"records": recs, "cases": 2, "evaluated": evaluated, "version": "x"}))
        return 0, ""
    monkeypatch.setattr(bench, "_run", run)
    ctl = bench.Case("C-z", "", "control", "", "torch291", "fuzz", dict(op="sum", ops=["sum"], seeds=[1, 2]))
    assert bench.run_fuzz(ctl, 60).status == status


def test_tool_failure_of_a_case_process_stops_the_bench(scratch, monkeypatch):
    """A case or fuzz worker process that exits 4 (a ToolError there: a Lean decider missing,
    stale or failing) is a ToolError of the bench (exit 4), not an ERROR or SUSPECT result."""
    from airlean.errors import ToolError
    monkeypatch.setattr(bench, "_run", lambda argv, timeout: (4, "TOOL FAILURE: no fuzzcheck"))
    case = bench.Case("C-z", "", "control", "", "torch291", "fuzz", dict(op="sum", ops=["sum"], seeds=[1]))
    with pytest.raises(ToolError, match="no fuzzcheck"):
        bench.run_fuzz(case, 60)
    with pytest.raises(ToolError, match="no fuzzcheck"):
        bench.execute(case, timeout=60, workers=1)
    with pytest.raises(ToolError, match="C-z: TOOL FAILURE: no fuzzcheck"):
        bench.run_case_isolated(case, timeout=60, workers=1)


def test_stage_mapping():
    assert bench._stage_of({"details": {"source": "gpu-nondeterminism"}}) == "A"
    assert bench._stage_of({"details": {"source": "lint"}}) == "lint"
    assert bench._stage_of({"details": {"source": "symb"}}) == "C"
    assert bench._stage_of({"kind": "launch-limit", "details": {}}) == "launch"
    assert bench._stage_of({"kind": "gpu-interp-mismatch", "details": {}}) == "D"
    assert bench._stage_of({"kind": "oob-read", "details": {}}) == "B"
    assert bench._stage_of({"kind": "dispatch-race", "details": {"source": "hazard"}}) == "hazard"


def test_san_finds_a_dispatch_race_through_the_hazard_checker(tmp_path, monkeypatch):
    """The bench runs the pipeline of `airlean analyze`, inter-dispatch checks
    included: a race between two dispatches is detected, at stage `hazard`."""
    from test_gaps import definite_races, recording, write

    from airlean.dispatch import load_jsonl
    monkeypatch.setenv("AIRLEAN_NO_GPU", "1")
    rec = write(tmp_path / "r.jsonl", recording())
    with definite_races():
        fs, _stats, _na = bench._analyze(load_jsonl(str(rec)), 1, rec)
    case = bench.Case("R", "R", "A", "race", "mlx0325", "san", dict(kinds=["dispatch-race"]))
    assert bench.judge_findings(case, fs, analysed=True)[:3] == (bench.DETECTED, "hazard", "DEFINITE")


def _r(id, bug, section, cls, status, known=None, origin="auto", findings=()):
    return dict(id=id, bug=bug, section=section, cls=cls, status=status, labelled_known=known,
                input_origin=origin, findings=list(findings))


def test_summary_counts_a_bug_once_with_its_best_path():
    rows = [
        _r("N11/fuzz", "N11", "A", "race", bench.DETECTED, known=True),
        _r("N11/lint", "N11", "A", "race", bench.MISSED),
        _r("X1", "X1", "A", "abort", bench.SUSPECT_ONLY),
        _r("X2", "X2", "A", "abort", bench.SKIP_NONE),
        _r("X3", "X3", "A", "memory", bench.SKIP_MEM),
        _r("X4", "X4", "A", "memory", bench.DETECTED, origin="targeted"),
        _r("X5/func", "X5", "A", "compiler", bench.CANDIDATE),
        _r("B-x", "B-x", "B", "memory", bench.MISSED),
        _r("C-a", "", "control", "", bench.CLEAN),
        _r("C-b", "", "control", "", bench.FP, findings=[{"tier": "confirmed"}, {"tier": "definite"}]),
        _r("C-c", "", "control", "", bench.ERROR),
        _r("C-d", "", "control", "", bench.NOT_ANALYSED),
    ]
    s = bench.summarize(rows)
    a = s["classes"]["A/all"]
    assert a["bugs"] == 6 and a["detected"] == 2 and a["detected_unaided"] == 1
    assert a["suspect_only"] == 1 and a["no_path"] == 1 and a["skipped_memory"] == 1 and a["candidate"] == 1
    assert a["labelled_known"] == 1 and a["rate"] == round(2 / 6, 3)
    assert s["classes"]["A/race"] == {**s["classes"]["A/race"], "bugs": 1, "detected": 1, "rate": 1.0}
    assert s["classes"]["all/all"]["bugs"] == 7
    assert s["classes"]["B/memory"]["missed"] == 1
    c = s["controls"]
    assert c["cases"] == 4 and c["clean"] == 1 and c["fp_cases"] == ["C-b"] and c["fp_findings"] == 2
    assert c["not_analysed"] == ["C-d"] and c["not_run"] == ["C-c"]
    text = bench.format_summary(s)
    assert "re-detected" in text and "recall" not in text
    assert "false-positive rate per control 1/2" in text      # C-a clean + C-b fp; C-c, C-d are no evidence


def test_wilson_interval_and_rule_of_three():
    lo, hi = bench.wilson(5, 7)                                 # race 5/7 -> 0.36-0.92
    assert (round(lo, 2), round(hi, 2)) == (0.36, 0.92)
    assert bench.wilson(0, 0) == (0.0, 1.0) and bench.wilson(3, 3)[1] == 1.0
    c = {"clean": 30, "fp_cases": []}
    assert "<= 0.100 (rule of three, 3/30" in bench.fp_bound(c)


def test_markdown_tables_list_cases_in_registry_order():
    cases = bench.registry()
    rows = [dict(_r("N33", "N33", "A", "numeric", bench.DETECTED, known=True), stage="fuzz", tier="CONFIRMED",
                 seconds=2.0),
            _r("C-N11-nightly", "", "control", "", bench.CLEAN)]
    md = bench.markdown_tables(rows, cases)
    assert "| N33 | N33 | numeric | torch 2.15.0 | fuzz `grad_max_pool2d` (1 seed), sig " \
           "`torch-maxpool-bwd-restrides-indices` | auto | fuzz | CONFIRMED | yes | detected | 2 |" in md
    assert "| C-N11-nightly |" in md and md.index("### Section B") < md.index("### Controls")


def _write(path, rows):
    path.write_text("".join(json.dumps(r) + "\n" for r in rows))
    return str(path)


def test_summary_exit_code_is_nonzero_only_for_a_control_false_positive(tmp_path, capsys):
    from airlean.errors import FINDINGS, OK
    m = {"airlean": "abc", "gpu": "Apple M4 Pro, 20 GPU cores"}
    clean = [_r("C-a", "", "control", "", bench.CLEAN), _r("C-d", "", "control", "", bench.NOT_ANALYSED),
             _r("X1", "X1", "A", "numeric", bench.MISSED)]
    for r in clean:
        r["manifest"] = m
    assert bench.main(["--summary", _write(tmp_path / "ok.jsonl", clean)]) == OK
    fp = _r("C-b", "", "control", "", bench.FP, findings=[{"tier": "definite"}])
    fp["manifest"] = m
    assert bench.main(["--summary", _write(tmp_path / "fp.jsonl", clean + [fp])]) == FINDINGS
    assert "C-b" in capsys.readouterr().out


def test_run_puts_the_manifest_on_every_line_and_exits_nonzero_on_a_control_fp(tmp_path, monkeypatch, capsys):
    from airlean.errors import FINDINGS
    monkeypatch.setattr(bench, "manifest", lambda: {"airlean": "abc"})
    monkeypatch.setattr(bench, "precheck", lambda c, m: None)

    def run(case, **kw):
        r = bench._result(case)
        r.status = bench.FP if case.id == "C-N33-nightly" else bench.CLEAN
        return r
    monkeypatch.setattr(bench, "run_case_isolated", run)
    out = tmp_path / "r.jsonl"
    assert bench.main(["--cases", "C-N33-nightly,C-N11-nightly", "--out", str(out)]) == FINDINGS
    rows = [json.loads(x) for x in out.read_text().splitlines()]
    assert len(rows) == 2 and all(r["manifest"] == {"airlean": "abc"} for r in rows)
    assert bench.main(["--cases", "C-N11-nightly"]) == 0
    capsys.readouterr()


def test_summary_refuses_mixed_manifests(tmp_path, capsys):
    from airlean.errors import USAGE
    a, b, c = (_r(i, "", "control", "", bench.CLEAN) for i in ("C-a", "C-b", "C-c"))
    a["manifest"] = {"airlean": "abc", "gpu": "M4", "python": "3.12.7"}
    b["manifest"] = {"airlean": "def", "gpu": "M4", "python": "3.12.7"}
    c["manifest"] = {"airlean": "abc", "gpu": "M4", "python": "3.12.7"}
    assert bench.main(["--summary", _write(tmp_path / "mixed.jsonl", [a, b])]) == USAGE
    err = capsys.readouterr().err
    assert "airlean" in err and "gpu" not in err
    # a superseded line (same id, earlier in the file) does not count
    b2 = dict(b, manifest=a["manifest"])
    assert bench.main(["--summary", _write(tmp_path / "rerun.jsonl", [a, b, b2, c])]) == 0
    assert bench.manifest_conflicts([a, dict(c, manifest={})]) == ["airlean", "gpu", "python"]


def test_select_cases():
    cases = bench.registry()
    assert [c.id for c in bench.select_cases(cases, "N11")] == ["N11/fuzz", "N11/lint"]
    assert all(c.control for c in bench.select_cases(cases, "C-*"))
    assert len(bench.select_cases(cases, "")) == len(cases)



def test_cases_that_match_nothing_are_a_usage_error(capsys):
    """A typo in --cases must not run nothing and exit 0 as if every control were clean."""
    with pytest.raises(SystemExit) as e:
        bench.main(["--cases", "C-no-such-case"])
    assert e.value.code == 2 and "C-no-such-case" in capsys.readouterr().err

def test_attribution_predicates_on_generated_cases():
    """The attribution predicates accept the historical seeds' cases (generation is deterministic
    and needs no GPU) and reject an unrelated case of the same op."""
    from airlean.fuzz.ops import registry
    from airlean.fuzz.runner import make_case
    reg = registry()
    if ("torch", "right_shift") not in reg:
        pytest.skip("torch ops not registered")
    c = make_case(reg[("torch", "right_shift")], 1075842275885904613, "torch")
    assert bench.ATTRS["o1"](c, {})
    other = None
    for s in range(200):
        x = make_case(reg[("torch", "right_shift")], s, "torch")
        if not bench.ATTRS["o1"](x, {}):
            other = x
            break
    assert other is not None


def test_fuzz_bug_cases_name_a_signature():
    """Every fuzz case of a bug names the KnownBug signature that labels it (the `attr`
    predicates are only a fallback)."""
    for c in bench.registry():
        if c.path == "fuzz" and not c.control:
            assert c.params.get("known"), c.id


def test_place_puts_bug_folder_cases_after_their_anchor():
    c = lambda i: bench.Case(i, i, "A", "numeric")
    extra = [("b", c("b2")), ("", c("a0")), ("b2", c("b3")), ("gone", c("z"))]
    assert [x.id for x in bench._place([c("a"), c("b"), c("d")], extra)] == ["a0", "a", "b", "b2", "b3", "d", "z"]


BUGDB_BENCH = """from airlean.dev.bench import _audit, _fz

ATTRS = {"z9": lambda case, rec: True}
VENVS = {"z9venv": "/nonexistent/python"}
CASES = [
    ("N11/fuzz", _fz("Z9", "Z9", "A", "numeric", "torch215", "argmax", [1], known="Z9", attr="z9")),
    ("B-mlx4740", _audit("Z9/audit", "Z9", "A", "abort", known="Z9", ops="ZOP,DIAG")),
]
"""


def test_bug_folder_cases_join_the_registry_and_the_committed_results(tmp_path, monkeypatch, capsys):
    """A bug folder's bench.py adds its cases at their anchors, its ATTRS/VENVS, and its ggml ops
    to the shared audit run; its bench_results.jsonl joins the committed results in registry order."""
    (tmp_path / "Z9").mkdir()
    (tmp_path / "Z9" / "bench.py").write_text(BUGDB_BENCH)
    monkeypatch.setenv("AIRLEAN_PRIVATE_BUGS", str(tmp_path))
    monkeypatch.setattr(bench, "ATTRS", dict(bench.ATTRS))
    monkeypatch.setattr(bench, "VENVS", dict(bench.VENVS))
    ids = [c.id for c in bench.registry()]
    assert ids[ids.index("N11/fuzz") + 1] == "Z9" and ids[ids.index("B-mlx4740") + 1] == "Z9/audit"
    assert "z9" in bench.ATTRS and "z9venv" in bench.VENVS
    assert {c.params["ops"] for c in bench.registry() if c.path == "ggml_audit"} == {"ZOP,DIAG"}
    m = {"airlean": "abc"}
    committed = tmp_path / "results.jsonl"
    _write(committed, [dict(_r("C-N11-nightly", "", "control", "", bench.NOT_ANALYSED), manifest=m),
                       dict(_r("N11/fuzz", "N11", "A", "race", bench.DETECTED), manifest=m)])
    _write(tmp_path / "Z9" / "bench_results.jsonl", [dict(_r("Z9", "Z9", "A", "numeric", bench.MISSED), manifest=m)])
    monkeypatch.setattr(bench, "RESULTS", committed)
    cases = bench.registry()
    assert [r["id"] for r in bench.read_results(committed, cases)] == ["N11/fuzz", "Z9", "C-N11-nightly"]
    other = tmp_path / "other.jsonl"
    other.write_text(committed.read_text())
    assert [r["id"] for r in bench.read_results(other, cases)] == ["N11/fuzz", "C-N11-nightly"]


@pytest.mark.slow
def test_bench_fixture_case_end_to_end(tmp_path):
    (case,) = bench.select_cases(bench.registry(), "B-mlx4772/fixture")
    r = bench.execute(case, timeout=300, workers=1)
    assert r.status == bench.DETECTED, r


def test_run_target_candle_invokes_rust_binary_and_accepts_metallib(scratch, monkeypatch):
    """Regression for A10: candle cases invoke the Rust binary directly (no `-m`) and keep
    `.metallib` dispatches (`d.library_path`) even when `d.source` is None."""
    from airlean.dispatch import BufferBinding, Dispatch
    from airlean.record import recorder as rec_mod

    seen = {}
    d_lib = Dispatch(
        kernel="kquant_q5_K", library_kind="file", library_path="/tmp/fake.metallib", source=None,
        dispatch_kind="threads", grid=(32, 1, 1), threads_per_threadgroup=(32, 1, 1),
        pid=1, seq=0, buffers=[BufferBinding(0, 16, data=bytes(16), data_valid=True)],
    )

    def fake_record(argv, out_path, **kw):
        seen["argv"] = argv
        Path(out_path).write_text(d_lib.to_json() + "\n")
        return [d_lib]

    def fake_analyze(ds, workers, rec, only=None):
        seen["only"] = only
        return ([{"kind": "oob-read", "tier": "definite", "kernel": "kquant_q5_K", "details": {}}],
                {"sem:analyzed": 1}, [])

    monkeypatch.setattr(rec_mod, "record", fake_record)
    monkeypatch.setattr(bench, "_analyze", fake_analyze)
    case = next(c for c in bench.registry() if c.id == "B-candle3863")
    res = bench.run_target(case, timeout=60, workers=1)
    assert "-m" not in seen["argv"]
    assert seen["argv"] == [bench.VENVS["candle"], "quantized"]
    assert seen["only"] == {d_lib.key()}
    assert res.status == bench.DETECTED
