"""Reports are pasted into issues: paths under the home
folder start with `~`, paths under the current folder are relative, Markdown in names is
escaped, and compiler stderr is clipped. GPU-free: recording and analysis are stubbed."""
import json

from forged import allow_forged, fault

from airlean import analyze, cli
from airlean.dispatch import DEFINITE, Dispatch
from airlean.engine.findings import DOCS
from airlean.record.recorder import ProgramStatus


def test_paths_markdown_and_stderr(monkeypatch, tmp_path, capsys):
    home = tmp_path / "home"
    proj = home / "proj"
    proj.mkdir(parents=True)
    monkeypatch.setenv("HOME", str(home))
    monkeypatch.chdir(proj)
    mine = Dispatch(kernel="my_*kernel*", library_path=str(proj / "build/k.metallib"), seq=0)
    other = Dispatch(kernel="b", library_path=str(home / "lib/o.metallib"), seq=1)
    near = f"{home}2/x.metallib"          # shares the home folder's prefix only
    findings = [fault("oob-write", DEFINITE, mine.kernel, f"near {near}", witness=mine.key()),
                fault("oob-read", DEFINITE, other.kernel, "m", witness=other.key(),
                        dispatch_origin=f"rec:pid=1 {home}/run.py")]
    stderr = f"metal failed: {home}/x.metal\n" + "error: bad\n" * 5000
    monkeypatch.setattr(cli, "_record", lambda c, out, a, snapshot=True: ([mine, other], ProgramStatus(0)))
    monkeypatch.setattr(analyze, "analyze_dispatches", lambda ds, **kw: analyze.Analysis(
        findings=findings, coverage=analyze.Coverage(launches=2, full=2),
        not_analysed=[("k_2", stderr)]))
    allow_forged(monkeypatch)
    cli.main(["check", "--out", str(tmp_path / "r.jsonl"), "--no-hazard", "--no-gpu",
              "--report", "r.md", "--json", "f.json", "-c", "pass"])

    out = capsys.readouterr().out
    assert "[metallib build/k.metallib]" in out and "[metallib ~/lib/o.metallib]" in out
    assert f"what to do with a finding: {cli.tidy(DOCS)}\n" in out      # every report links it (M1-34)

    report = (proj / "r.md").read_text()
    assert cli.md(near) in report                 # left as it is
    rest = report.replace(cli.md(near), "")
    assert cli.md(str(tmp_path)) not in rest and str(tmp_path) not in rest
    assert r"in my\_\*kernel\* [metallib build/k.metallib]" not in report   # brackets escaped too
    assert r"in my\_\*kernel\* \[metallib build/k.metallib\]" in report
    assert r"\[metallib \~/lib/o.metallib\]" in report
    assert r"origin: \~/run.py" in report and "rec:pid" not in report and "stats:" not in report
    assert r"- k\_2: metal failed: \~/x.metal error: bad" in report
    assert len(report) < 2100 and r"more characters\]" in report
    assert f"what to do with a finding: {cli.md(cli.tidy(DOCS))}\n" in report

    doc = json.loads((proj / "f.json").read_text())
    assert doc["docs"] == DOCS and DOCS.startswith("/") and DOCS.endswith("/docs/findings.md")
    assert str(home) + "/" not in json.dumps(doc)
    assert doc["findings"][1]["details"]["owner"] == "metallib ~/lib/o.metallib"
    assert doc["findings"][0]["details"]["owner"] == "metallib build/k.metallib"
    reason = doc["not_analysed"][0]["reason"]
    assert reason.startswith("metal failed: ~/x.metal\nerror: bad\n") and len(reason) < 700


def test_clip_keeps_short_text():
    assert cli.clip("one\ntwo\n") == "one\ntwo"
    assert cli.clip("x\n" * 10).endswith("[... 8 more characters]")
