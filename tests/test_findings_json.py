"""`--json` writes one findings document that validates against docs/schema/findings-v1.json.
GPU-free: recording and analysis are stubbed. The validator below covers
the JSON Schema keywords the schema uses; jsonschema is not a dependency."""
import json

import pytest

import airlean
from airlean import analyze, cli
from airlean.dispatch import DEFINITE, SUSPECT, Dispatch, Finding
from airlean.errors import FINDINGS, UNTRUSTED
from airlean.paths import REPO
from airlean.record.recorder import ProgramStatus
from forged import allow_forged, fault

SCHEMA = json.loads((REPO / "docs/schema/findings-v1.json").read_text())
TYPES = {"object": dict, "array": list, "string": str, "integer": int, "boolean": bool, "null": type(None)}


def errors(x, s, where="$") -> list:
    """Where `x` breaks schema `s` (type, const, enum, required, properties,
    additionalProperties, items, $ref to #/$defs)."""
    if "$ref" in s:
        s = SCHEMA["$defs"][s["$ref"].split("/")[-1]]
    out = []
    types = s.get("type")
    if types and not any(isinstance(x, TYPES[t]) and not (t == "integer" and isinstance(x, bool))
                         for t in ([types] if isinstance(types, str) else types)):
        return [f"{where}: not {types}"]
    if "const" in s and x != s["const"]:
        out.append(f"{where}: not {s['const']!r}")
    if "enum" in s and x not in s["enum"]:
        out.append(f"{where}: not one of {s['enum']}")
    if isinstance(x, dict):
        out += [f"{where}: no {k}" for k in s.get("required", []) if k not in x]
        for k, v in x.items():
            sub = s.get("properties", {}).get(k, s.get("additionalProperties"))
            if isinstance(sub, dict):
                out += errors(v, sub, f"{where}.{k}")
    if isinstance(x, list) and "items" in s:
        for i, v in enumerate(x):
            out += errors(v, s["items"], f"{where}[{i}]")
    return out


def _check(monkeypatch, tmp_path, ds, findings, st=ProgramStatus(0), js=None):
    monkeypatch.setattr(cli, "_record", lambda c, out, a, snapshot=True: (ds, st))
    monkeypatch.setattr(analyze, "analyze_dispatches", lambda ds, **kw: analyze.Analysis(
        findings=list(findings), coverage=analyze.Coverage(launches=len(ds), full=len(ds)),
        not_analysed=[("k2", "no AIR")]))
    allow_forged(monkeypatch)
    code = cli.main(["check", "--out", str(tmp_path / "r.jsonl"), "--no-hazard", "--no-gpu",
                     "--json", str(js or tmp_path / "f.json"), "-c", "pass"])
    return code, None if js == "-" else json.loads((tmp_path / "f.json").read_text())


def test_document_with_findings_validates(monkeypatch, tmp_path):
    site = tmp_path / "site-packages"
    (site / "mlx/lib").mkdir(parents=True)
    (site / "mlx-0.32.4.dist-info").mkdir()
    d = Dispatch(kernel="softmax", library_path=str(site / "mlx/lib/mlx.metallib"))
    f = fault("oob-read", DEFINITE, "softmax", "m", line=7, thread=((1, 0, 0), (3, 0, 0)),
                witness=d.key())
    code, doc = _check(monkeypatch, tmp_path, [d], [f, Finding("race", SUSPECT, "softmax", "m")])
    assert errors(doc, SCHEMA) == []
    assert code == doc["exit_code"] == FINDINGS
    assert (doc["schema"], doc["schema_version"]) == ("airlean-findings", 1)
    assert doc["airlean_version"] == airlean.__version__
    assert doc["environment"]["libraries"] == ["mlx 0.32.4"]
    assert [x["tier"] for x in doc["findings"]] == [DEFINITE, SUSPECT]
    assert doc["findings"][0]["details"]["owner"] == "library mlx 0.32.4"
    assert doc["findings"][0]["thread"] == [[1, 0, 0], [3, 0, 0]]
    assert doc["not_analysed"] == [{"kernel": "k2", "reason": "no AIR"}]
    assert doc["coverage"]["launches"] == 1


def test_a_clean_run_writes_the_document(monkeypatch, tmp_path):
    code, doc = _check(monkeypatch, tmp_path, [Dispatch(kernel="k")], [], st=ProgramStatus(1))
    assert errors(doc, SCHEMA) == []
    assert code == doc["exit_code"] == UNTRUSTED and doc["findings"] == []
    assert doc["notes"] == ["run not trustworthy: the program exited with status 1"]


@pytest.mark.parametrize("change", [
    lambda d: d.pop("coverage"),
    lambda d: d["findings"].append({**d["findings"][0], "tier": "bogus"}),
    lambda d: d["coverage"]["sampled"].append({"kernel": "k"}),
    lambda d: d.update(schema_version=2),
])
def test_the_validator_sees_a_broken_document(monkeypatch, tmp_path, change):
    d = Dispatch(kernel="k")
    _, doc = _check(monkeypatch, tmp_path, [d], [fault("oob-read", DEFINITE, "k", "m", witness=d.key())])
    change(doc)
    assert errors(doc, SCHEMA)


def test_json_to_stdout(monkeypatch, tmp_path, capsys):
    """`--json -`: stdout holds the document alone, every other line goes to stderr."""
    d = Dispatch(kernel="k")
    code, _ = _check(monkeypatch, tmp_path, [d], [fault("oob-read", DEFINITE, "k", "m", witness=d.key())],
                     js="-")
    out, err = capsys.readouterr()
    doc = json.loads(out)
    assert errors(doc, SCHEMA) == [] and code == doc["exit_code"] == FINDINGS
    assert "[DEFINITE] oob-read in k" in err and "coverage: 1 launches recorded" in err
    assert not (tmp_path / "-").exists()


def test_environment_names_the_analyser_and_the_recorded_program(monkeypatch, tmp_path, capsys):
    """The document and the report carry the analyser's environment and, from
    the recording's start lines, the recorded program's."""
    env = {"executable": "/venv/bin/python", "python": "3.12.7", "macos": "26.2", "macos_build": "25C56",
           "gpu": "Apple M4 Pro", "gpu_family": "apple9", "metal": "383.1"}
    (tmp_path / "r.jsonl.meta.jsonl").write_text("".join(
        json.dumps({"phase": "start", "pid": p, "epoch": 1, "env": env}) + "\n" for p in (1, 2)))
    monkeypatch.setattr(cli, "_record", lambda c, out, a, snapshot=True: ([], ProgramStatus(0)))
    cli.main(["check", "--out", str(tmp_path / "r.jsonl"), "--no-gpu", "--allow-empty",
              "--json", str(tmp_path / "f.json"), "--report", str(tmp_path / "r.md"), "-c", "pass"])
    doc = json.loads((tmp_path / "f.json").read_text())
    assert errors(doc, SCHEMA) == []
    e = doc["environment"]
    assert e["recorded"] == [env]       # one entry per distinct environment
    assert e["macos_build"] and e["python"] and "airlean_commit" in e     # null when installed
    assert "program ran in /venv/bin/python (Python 3.12.7)" in capsys.readouterr().out
    report = (tmp_path / "r.md").read_text()
    assert f"AIRLean {airlean.__version__}" + (f" ({e['airlean_commit']})" if e["airlean_commit"] else "") in report
    assert "recorded: /venv/bin/python (Python 3.12.7) on macOS 26.2 (25C56), Apple M4 Pro (apple9)" in report


def test_report_requires_the_schema_keys():
    from airlean import cli
    assert list(cli.DOC_REQUIRED) == SCHEMA["required"]


def test_witness_replay_reason_counts_in_json_stats_and_coverage(monkeypatch, tmp_path):
    """Per-reason counts for 'cannot check' and 'no checker' appear in stats and coverage."""
    from collections import Counter
    d = Dispatch(kernel="k")
    f_no_chk = Finding("race", DEFINITE, "k", "m", line=4, thread=((0, 0, 0), (0, 0, 0)),
                       other_thread=((0, 0, 0), (1, 0, 0)),
                       details={"source": "hazard-sem", "rule": "race-threadgroup"})
    st = Counter({"lean:cannot check": 2, "lean:cannot check:replay: unsupported op": 2})
    monkeypatch.setattr(cli, "_record", lambda c, out, a, snapshot=True: ([d], ProgramStatus(0)))
    monkeypatch.setattr(analyze, "analyze_dispatches", lambda ds, **kw: analyze.Analysis(
        findings=[f_no_chk], stats=st, coverage=analyze.Coverage(launches=1, full=1)))
    js = tmp_path / "f.json"
    cli.main(["check", "--out", str(tmp_path / "r.jsonl"), "--no-hazard", "--no-gpu", "--preview",
              "--json", str(js), "-c", "pass"])
    doc = json.loads(js.read_text())
    assert errors(doc, SCHEMA) == []
    assert doc["stats"]["lean:cannot check:replay: unsupported op"] == 2
    assert doc["coverage"]["lean_cannot_check"] == {"replay: unsupported op": 2}
    assert doc["stats"]["lean:no checker"] == 1
    assert any(k.startswith("lean:no checker:") for k in doc["stats"])
    assert sum(doc["coverage"]["lean_no_checker"].values()) == 1
