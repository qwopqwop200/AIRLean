"""The command line's help and names: user commands are listed apart
from developer commands, `analyse` is accepted, and `repro known --help` prints its help."""
import pytest

from airlean import analyze, cli
from airlean.errors import OK

USER = ["check", "analyze", "record", "kernel", "export", "setup", "doctor", "demo", "selftest", "clean",
        "rec", "verify", "report", "diff", "merge", "stream", "osv", "report-fp", "nan-origin", "explain",
        "env", "perf", "diagnose", "prove", "verify-opt", "metallib-audit", "hw-litmus", "verify-det",
        "webgpu-gate", "const-time", "air-reduce", "check-batch-invariant", "init", "completion"]
DEVELOPER = ["suite", "regress", "fuzz", "fuzz-model", "fuzzsan", "upstream-check", "repro", "versions", "facts",
             "hunt"]


def test_help_groups_user_and_developer_commands():
    p = cli.build_parser()
    text = p.format_help()
    user, dev = text.split("Developer commands")
    for c in USER:
        assert f"\n  {c} " in user and f"\n  {c} " not in dev
    assert "\n  dev " in dev and "\n  dev " not in user
    # top-level parser has user commands + dev + analyse alias
    top_choices = p._subparsers._group_actions[0].choices
    assert set(top_choices) == {*USER, "dev", "analyse"}
    # dev subparser holds every developer command
    dev_choices = top_choices["dev"]._subparsers._group_actions[0].choices
    assert set(dev_choices) == set(DEVELOPER)


def test_analyse_is_analyze(monkeypatch, tmp_path):
    rec = tmp_path / "r.jsonl"
    rec.write_text("")
    monkeypatch.setattr(analyze, "analyze_dispatches", lambda ds, **kw: analyze.Analysis())
    assert cli.main(["analyse", str(rec), "--no-hazard", "--allow-empty"]) == OK


def test_command_help_has_a_description(capsys):
    with pytest.raises(SystemExit) as e:
        cli.main(["check", "--help"])
    assert e.value.code == 0 and "record a program and analyse it" in capsys.readouterr().out


def test_repro_known_help(capfd):
    assert cli.main(["dev", "repro", "known", "--help"]) == 0
    out, err = capfd.readouterr()
    assert "usage: airlean dev repro known" in out and "mlx_softmax_many_rows" in out and "Traceback" not in err
    assert cli.main(["dev", "repro", "known", "no_such_check"]) == 2
    assert "unknown check no_such_check" in capfd.readouterr().err


def test_python_dash_m_airlean_runs_the_cli():
    """`python -m airlean` is the CLI (handy with PYTHONPATH pointing at a checkout)."""
    import subprocess
    import sys
    p = subprocess.run([sys.executable, "-m", "airlean", "check", "--help"], capture_output=True, text=True, timeout=120)
    assert p.returncode == 0 and "usage: airlean check" in p.stdout, p.stderr
