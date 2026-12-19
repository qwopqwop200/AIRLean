"""SARIF, JUnit and GitHub outputs from the findings document, the suppression file and the
configuration file. GPU-free: recording and analysis are stubbed as
in test_findings_json."""
import json
import xml.etree.ElementTree as ET

import pytest
from forged import allow_forged, fault
from test_findings_json import SCHEMA, errors

from airlean import analyze, cli
from airlean.dispatch import DEFINITE, SUSPECT, Dispatch, Finding
from airlean.engine import config
from airlean.errors import FINDINGS, OK, USAGE
from airlean.record.recorder import ProgramStatus
from airlean.report import output


@pytest.fixture
def run(monkeypatch, tmp_path):
    """cli.main(check ARGS) in tmp_path on one mlx 0.32.4 launch with the given findings:
    (exit code, findings document)."""
    monkeypatch.chdir(tmp_path)
    site = tmp_path / "site-packages"
    (site / "mlx/lib").mkdir(parents=True)
    (site / "mlx-0.32.4.dist-info").mkdir()
    d = Dispatch(kernel="softmax", library_path=str(site / "mlx/lib/mlx.metallib"))

    def go(findings, *args):
        for f in findings:
            f.witness = d.key()
        monkeypatch.setattr(cli, "_record", lambda c, out, a, snapshot=True: ([d], ProgramStatus(0)))
        monkeypatch.setattr(analyze, "analyze_dispatches", lambda ds, **kw: analyze.Analysis(
            findings=list(findings), coverage=analyze.Coverage(launches=1, full=1)))
        allow_forged(monkeypatch)
        code = cli.main(["check", "--out", "r.jsonl", "--no-hazard", "--no-gpu", "--json", "f.json",
                         *args, "-c", "pass"])
        return code, json.loads((tmp_path / "f.json").read_text()) if (tmp_path / "f.json").exists() else None
    return go


def oob(tmp_path):
    return fault("oob-read", DEFINITE, "softmax", "read past the end", line=7, src=f"{tmp_path}/k.py:12",
                   thread=((1, 0, 0), (3, 0, 0)))


def check_sarif(log: dict) -> None:
    """The parts of the SARIF 2.1.0 schema (sarif-schema-2.1.0.json) the output uses: required
    properties, enums and types. The schema itself is not vendored (OASIS licence terms)."""
    assert log["version"] == "2.1.0" and isinstance(log["runs"], list)
    for r in log["runs"]:
        drv = r["tool"]["driver"]
        assert isinstance(drv["name"], str) and all(isinstance(x["id"], str) for x in drv["rules"])
        for inv in r["invocations"]:
            assert isinstance(inv["executionSuccessful"], bool) and isinstance(inv["exitCode"], int)
            assert all(isinstance(n["message"]["text"], str) for n in inv["toolExecutionNotifications"])
        for x in r["results"]:
            assert isinstance(x["message"]["text"], str) and x["level"] in ("none", "note", "warning", "error")
            assert drv["rules"][x["ruleIndex"]]["id"] == x["ruleId"]
            for loc in x["locations"]:
                if "physicalLocation" in loc:
                    p = loc["physicalLocation"]
                    assert isinstance(p["artifactLocation"]["uri"], str) and p["region"]["startLine"] >= 1
                assert all(isinstance(lg["name"], str) for lg in loc["logicalLocations"])
            assert all(isinstance(v, str) for v in x["partialFingerprints"].values())
            for s in x.get("suppressions", []):
                assert s["kind"] in ("inSource", "external") and isinstance(s["justification"], str)
                assert s.get("status") in (None, "accepted", "underReview")
            for rl in x.get("relatedLocations", []):
                assert isinstance(rl["id"], int) and rl["id"] >= 1
                assert isinstance(rl["message"]["text"], str)
            for cf in x.get("codeFlows", []):
                assert isinstance(cf["threadFlows"], list) and len(cf["threadFlows"]) >= 1
                for tf in cf["threadFlows"]:
                    assert isinstance(tf["locations"], list) and len(tf["locations"]) >= 1
                    for tfl in tf["locations"]:
                        assert isinstance(tfl["location"], dict)
                        assert isinstance(tfl.get("nestingLevel", 0), int)


def test_formats_from_one_document(run, tmp_path, monkeypatch):
    monkeypatch.setenv("GITHUB_STEP_SUMMARY", str(tmp_path / "summary.md"))
    code, doc = run([oob(tmp_path), Finding("race", SUSPECT, "softmax", "m")],
                    "--format", "sarif:o/a.sarif", "--format", "junit:o/a.xml", "--format", "github:o/a.txt")
    assert code == FINDINGS and errors(doc, SCHEMA) == []
    f = doc["findings"][0]
    assert f["src"] == "k.py:12" and f["fingerprint"] == output.fingerprint("oob-read", "softmax", "/x/k.py:12", 7)

    log = json.loads((tmp_path / "o/a.sarif").read_text())
    check_sarif(log)
    rules = {r["id"]: r for r in log["runs"][0]["tool"]["driver"]["rules"]}
    assert rules["oob-read"]["properties"]["cwe"] == "CWE-125"
    assert "external/cwe/cwe-125" in rules["oob-read"]["properties"]["tags"]
    assert rules["oob-read"]["properties"]["security-severity"] == "7.5"
    assert rules["oob-read"]["help"]["text"]
    assert rules["race"]["properties"]["cwe"] == "CWE-362"
    assert f["cwe"] == "CWE-125" and f["security_severity"] == "7.5"
    res = log["runs"][0]["results"]
    assert [(x["ruleId"], x["level"]) for x in res] == [("oob-read", "error"), ("race", "note")]
    assert res[0]["properties"]["cwe"] == "CWE-125"
    assert res[0]["locations"][0]["physicalLocation"] == {"artifactLocation": {"uri": "k.py"},
                                                          "region": {"startLine": 12}}
    assert "physicalLocation" not in res[1]["locations"][0]
    assert res[0]["partialFingerprints"] == {"airlean/v2": f["fingerprint"]}
    assert res[0]["properties"]["owner"] == "library mlx 0.32.4"

    suite = ET.parse(tmp_path / "o/a.xml").getroot()
    assert suite.get("tests") == "3" and suite.get("failures") == "1" and suite.get("skipped") == "1"
    cases = suite.findall("testsuite/testcase")
    assert cases[0].get("name") == "run" and len(cases[0]) == 0
    assert cases[1].find("failure").get("message").startswith("[DEFINITE] oob-read in softmax")

    lines = (tmp_path / "o/a.txt").read_text().splitlines()
    assert lines == ["::error file=k.py,line=12,title=[DEFINITE] oob-read in softmax [library mlx 0.32.4]"
                     "::k.py:12: read past the end"]      # SUSPECT is not annotated
    s = (tmp_path / "summary.md").read_text()
    assert "1 CONFIRMED" not in s and "0 CONFIRMED, 1 DEFINITE, 1 SUSPECT" in s and "| SUSPECT | race" in s


def test_one_output_on_stdout(run, capsys):
    code, _ = run([oob("")], "--format", "sarif")
    out = capsys.readouterr().out
    assert code == FINDINGS and json.loads(out)["version"] == "2.1.0"     # stdout holds only the SARIF
    assert run([], "--format", "sarif", "--format", "github")[0] == USAGE


def test_report_converts_a_saved_document(run, tmp_path, capsys):
    assert run([oob(tmp_path)])[0] == FINDINGS
    capsys.readouterr()
    assert cli.main(["report", "f.json", "--format", "github"]) == OK
    assert capsys.readouterr().out.startswith("::error file=k.py,line=12,title=[DEFINITE] oob-read")
    for bad in ({}, {"schema": "airlean-findings", "schema_version": 1}):     # the second lacks keys
        (tmp_path / "x.json").write_text(json.dumps(bad))
        assert cli.main(["report", "x.json", "--format", "junit"]) == USAGE
    assert cli.main(["report", "f.json"]) == USAGE


def test_github_annotations_are_capped_and_escaped():
    fs = [dict(kind="race", tier=DEFINITE, kernel=f"k{i}", message="a\nb%", src="", line=0, details={},
               group=i) for i in range(12)]
    doc = {"findings": fs, "notes": ["the program exited with status 1"], "exit_code": 1}
    lines = output.github(doc).splitlines()
    assert len(lines) == output.ANNOTATIONS + 2 and lines[0] == "::error title=[DEFINITE] race in k0::a%0Ab%25"
    assert lines[-2].startswith("::warning title=AIRLean::2 more groups")


RULE = """[[suppress]]
kind = "oob-read"
kernel = "soft.*"
library = "mlx"
versions = "{versions}"
reason = "fixed upstream in 0.33"
"""


def test_suppressed_findings_are_listed_and_do_not_count(run, tmp_path, capsys):
    (tmp_path / ".airlean-suppress.toml").write_text(RULE.format(versions=">=0.32, <0.33"))
    code, doc = run([oob(tmp_path)], "--format", "sarif:a.sarif")
    out = capsys.readouterr().out
    assert code == doc["exit_code"] == OK and errors(doc, SCHEMA) == []
    assert doc["findings"][0]["details"]["suppressed"] == "fixed upstream in 0.33"
    assert "[DEFINITE] oob-read in softmax: fixed upstream in 0.33" in out and "read past the end" not in out
    res = json.loads((tmp_path / "a.sarif").read_text())["runs"][0]["results"][0]
    assert res["suppressions"] == [{"kind": "external", "status": "accepted",
                                    "justification": "fixed upstream in 0.33"}]
    # outside the version range the finding is back
    (tmp_path / ".airlean-suppress.toml").write_text(RULE.format(versions=">=0.33"))
    assert run([oob(tmp_path)])[0] == FINDINGS


def test_suppression_by_fingerprint_and_bad_files(run, tmp_path, capsys):
    fp = output.fingerprint("oob-read", "softmax", "k.py:12", 7)
    (tmp_path / "s.toml").write_text(f'[[suppress]]\nfingerprint = "{fp}"\nreason = "known"\n')
    assert run([oob(tmp_path)], "--suppress", "s.toml")[0] == OK
    for bad in ['[[suppress]]\nkind = "oob-read"\nkernel = "x"\n',                  # no reason
                '[[suppress]]\nkind = "oob-read"\nreason = "r"\n',                   # kind without kernel
                '[[suppress]]\nkind = "oob"\nkernel = "x"\nreason = "r"\n',          # unknown kind
                '[[suppress]]\nfingerprint = "f"\nlibrary = "mlx"\nreason = "r"\n']:  # library, no versions
        (tmp_path / "s.toml").write_text(bad)
        capsys.readouterr()
        assert run([oob(tmp_path)], "--suppress", "s.toml")[0] == USAGE
        assert "recorded" not in capsys.readouterr().out        # refused before the program ran


def test_suppression_lifecycle_expires_unused_and_format_rule(run, tmp_path, capsys):
    """Expired rules stop suppressing and warn; active rules matching 0 findings warn;
    `--format suppress` / `config.format_rule` emit valid loadable TOML rules."""
    fp = output.fingerprint("oob-read", "softmax", "k.py:12", 7)
    # Expired rule does not suppress and warns; unused active rule warns
    (tmp_path / "s.toml").write_text(
        f'[[suppress]]\nfingerprint = "{fp}"\nexpires = "2020-01-01"\nreason = "old"\n\n'
        f'[[suppress]]\nkind = "race"\nkernel = "other"\nexpires = 2099-01-01\nreason = "unused"\n'
    )
    code, _ = run([oob(tmp_path)], "--suppress", "s.toml")
    err = capsys.readouterr().err
    assert code == FINDINGS
    assert "suppression rule expired (2020-01-01)" in err and "(old)" in err
    assert "suppression rule matched 0 findings" in err and "(unused)" in err

    # Active future-dated rule suppresses without warning
    (tmp_path / "s.toml").write_text(
        f'[[suppress]]\nfingerprint = "{fp}"\nexpires = 2099-12-31\nreason = "active"\n'
    )
    code, _ = run([oob(tmp_path)], "--suppress", "s.toml")
    err = capsys.readouterr().err
    assert code == OK and "suppression rule" not in err

    # Bad expires value is a usage error
    for bad in ('expires = "not-a-date"', 'expires = "2026-02-30"', 'expires = 2026-01-01T00:00:00'):
        (tmp_path / "s.toml").write_text(f'[[suppress]]\nfingerprint = "{fp}"\n{bad}\nreason = "x"\n')
        assert run([oob(tmp_path)], "--suppress", "s.toml")[0] == USAGE

    # Draft rule emitted by --format suppress loads cleanly and suppresses the finding
    sup_out = tmp_path / "draft.toml"
    code, _ = run([oob(tmp_path)], "--format", f"suppress:{sup_out}")
    assert code == FINDINGS
    text = sup_out.read_text()
    assert f'fingerprint = "{fp}"' in text and 'library = "mlx"' in text and 'versions = "==0.32.4"' in text
    assert len(config.load_suppressions(sup_out)) == 1
    assert run([oob(tmp_path)], "--suppress", str(sup_out))[0] == OK
    # Direct helper on Finding with expires
    stanza = config.format_rule(oob(tmp_path), reason="accepted", expires="2099-01-01")
    (tmp_path / "one.toml").write_text(stanza)
    (r,) = config.load_suppressions(tmp_path / "one.toml")
    assert r.fingerprint == fp and str(r.expires) == "2099-01-01" and r.reason == "accepted"


def test_version_ranges():
    assert config.in_range("0.32.4", ">=0.32, <0.33") and config.in_range("0.32", "==0.32.0")
    assert not config.in_range("0.33.0", ">=0.32,<0.33") and not config.in_range("unknown", ">=0")
    with pytest.raises(ValueError):
        config.in_range("1", "~=1")


def test_config_file_sets_defaults_and_the_command_line_wins(run, tmp_path, capsys):
    (tmp_path / "airlean.toml").write_text('fail-on = "confirmed"\nkernel = ["soft*", "x"]\nall = true\n')
    code, _ = run([oob(tmp_path)])
    err = capsys.readouterr().err
    assert code == OK and "airlean.toml: fail-on=confirmed kernel=soft*,x all=true" in err
    code, _ = run([oob(tmp_path)], "--fail-on", "definite", "--kernel", "softmax")
    assert code == FINDINGS and "fail-on=definite kernel=softmax all=true" in capsys.readouterr().err


def test_config_from_pyproject_and_bad_keys(run, tmp_path, capsys):
    (tmp_path / "pyproject.toml").write_text('[tool.airlean]\nfail-on = "suspect"\n')
    assert run([Finding("race", SUSPECT, "softmax", "m")])[0] == FINDINGS
    for bad in ('json = "x.json"\n', 'no-such-option = 1\n', 'fail-on = "sometimes"\n', 'all = "yes"\n',
                'threadgroups = "some"\n', 'fail-on = \n'):
        (tmp_path / "pyproject.toml").write_text("[tool.airlean]\n" + bad)
        assert run([])[0] == USAGE
    (tmp_path / "pyproject.toml").write_text('[tool]\nairlean = 1\n')    # exit 2, not a crash's 1
    assert run([])[0] == USAGE
    (tmp_path / "pyproject.toml").write_text('tool = 3\n')               # not ours: no configuration
    assert run([])[0] == OK
    capsys.readouterr()
    (tmp_path / "pyproject.toml").write_text('[tool.other]\n')
    run([])
    assert "config" not in capsys.readouterr().err      # no [tool.airlean]: no configuration


def test_junit_and_github_hold_any_text():
    """A kernel name or message with a control character, quotes or a lone surrogate (from a
    recording read with surrogateescape) still gives well-formed XML; a note is shown once,
    under its own prefix."""
    f = dict(kind="race", tier=DEFINITE, kernel='k"\x1b<', message="a\x00b\udcff & 'c'", src="", line=0,
             details={}, group=1)
    notes = ["tool failure: worker pool died", "run not trustworthy: the program exited with status 1"]
    doc = {"findings": [f], "notes": notes, "exit_code": 1, "airlean_version": "0",
           "coverage": {"full": 1, "launches": 1, "gpu_validation": None}}
    cases = ET.fromstring(output.junit(doc).encode()).findall("testsuite/testcase")
    assert cases[1].get("name") == 'race in k"�<' and "a�b� & 'c'" in cases[1][0].get("message")
    assert output.github(doc).splitlines()[1:] == [f"::warning title=AIRLean::{n}" for n in notes]
    assert [x for x in output.summary(doc).splitlines() if x.startswith("- ")] == [f"- {n}" for n in notes]


def test_a_group_with_a_suppressed_finding_shows_the_others(run, tmp_path, capsys):
    """Two races with the same witness threads (one group) at different lines (two
    fingerprints): suppressing the first must not hide the second, which gives exit 1."""
    t = ((0, 0, 0), (1, 0, 0)), ((0, 0, 0), (2, 0, 0))
    a, b = (fault("race", DEFINITE, "softmax", f"race at {n}", line=n, src=f"k.py:{n}", thread=t[0],
                    other_thread=t[1]) for n in (3, 9))
    (tmp_path / "s.toml").write_text(f'[[suppress]]\nfingerprint = "{output.finding_fingerprint(a)}"\n'
                                     'reason = "known"\n')
    code, doc = run([a, b], "--suppress", "s.toml", "--report", "r.md")
    out = capsys.readouterr().out
    assert code == doc["exit_code"] == FINDINGS
    assert "race at 9" in out and "race at 3" not in out and "[DEFINITE] race in softmax: known" in out
    report = (tmp_path / "r.md").read_text()       # each its own entry; the suppressed one says so
    assert report.index("race at 9") < report.index("race at 3") < report.index(
        "suppressed, not counted in the exit status: known")


def test_summary_does_not_point_to_all_when_suspects_are_shown(run, capsys):
    assert run([Finding("race", SUSPECT, "softmax", "m")])[0] == OK
    assert "(1 SUSPECT, shown with --all)" in capsys.readouterr().out
    assert run([Finding("race", SUSPECT, "softmax", "m")], "--all")[0] == OK
    out = capsys.readouterr().out
    assert "[SUSPECT] race in softmax" in out and "(1 SUSPECT)" in out
