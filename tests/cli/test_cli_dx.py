"""CLI developer-experience tests: `.py` auto-interpreter wrapping, `airlean init`,
`airlean kernel --watch`, and `init`/`mcp` parser + completion wiring. GPU-free."""
from __future__ import annotations

import io
import re
import sys
from pathlib import Path
from types import SimpleNamespace

import pytest

from airlean import analyze, cli
from airlean.cli import init_cmd, watch
from airlean.engine import config
from airlean.errors import OK, TOOL, USAGE, ToolError, UsageError
from airlean.record.recorder import ProgramStatus

REPO = Path(__file__).resolve().parents[2]


# --------------------------------------------------------------------------- .py auto-interpreter wrapping

@pytest.mark.parametrize("with_sep", [False, True])
def test_check_auto_wraps_py_script(tmp_path: Path, monkeypatch, with_sep: bool):
    monkeypatch.chdir(tmp_path)
    script = tmp_path / "train.py"
    script.write_text("print('ok')\n", encoding="utf-8")

    captured: dict = {}

    def fake_record(cmd, out, a, snapshot=True):
        captured["cmd"] = list(cmd)
        return [], ProgramStatus(0)

    monkeypatch.setattr(cli, "_record", fake_record)
    monkeypatch.setattr(cli, "_analyze_and_print", lambda *args, **kwargs: analyze.Analysis())
    monkeypatch.setattr(cli, "ran_in", lambda _out: [])
    monkeypatch.setattr(cli, "coverage_warning", lambda _out, _n: None)
    monkeypatch.setattr(cli.doctor, "untested_warning", lambda: None)

    argv = ["check", "--allow-empty", "--out", str(tmp_path / "rec.jsonl")]
    if with_sep:
        argv.append("--")
    argv += [str(script), "--steps", "4"]

    assert cli.main(argv) == OK
    assert captured["cmd"] == [sys.executable, str(script), "--steps", "4"]


@pytest.mark.parametrize("with_sep", [False, True])
def test_record_auto_wraps_py_script(tmp_path: Path, monkeypatch, with_sep: bool):
    monkeypatch.chdir(tmp_path)
    script = tmp_path / "run.py"
    script.write_text("pass\n", encoding="utf-8")

    captured: dict = {}

    def fake_record(cmd, out, a, snapshot=True):
        captured["cmd"] = list(cmd)
        return [], ProgramStatus(0)

    monkeypatch.setattr(cli, "_record", fake_record)
    monkeypatch.setattr(cli, "ran_in", lambda _out: [])
    monkeypatch.setattr(cli, "coverage_warning", lambda _out, _n: None)
    monkeypatch.setattr(cli, "recording_gaps", lambda _out, _ds: [])

    argv = ["record", str(tmp_path / "out.jsonl"), "--allow-empty"]
    if with_sep:
        argv.append("--")
    argv += [str(script), "arg1"]

    assert cli.main(argv) == OK
    assert captured["cmd"] == [sys.executable, str(script), "arg1"]


@pytest.mark.parametrize("with_sep", [False, True])
def test_nan_origin_auto_wraps_py_script(tmp_path: Path, monkeypatch, with_sep: bool):
    from airlean.checks import nan as nan_mod
    from airlean.record import recorder as rec_mod

    monkeypatch.chdir(tmp_path)
    script = tmp_path / "model.py"
    script.write_text("pass\n", encoding="utf-8")

    captured: dict = {}

    def fake_record(cmd, out, **kwargs):
        captured["cmd"] = list(cmd)
        fake_record.last_status = ProgramStatus(0)
        return []

    fake_record.last_status = ProgramStatus(0)
    monkeypatch.setattr(rec_mod, "record", fake_record)
    monkeypatch.setattr(rec_mod, "check_interposable", lambda exe, allow_resign=False: exe)
    monkeypatch.setattr(nan_mod, "dispatch_origin", lambda rec: [])
    monkeypatch.setattr(nan_mod, "report_lines", lambda origins, **kw: ["no non-finite outputs"])

    argv = ["nan-origin"]
    if with_sep:
        argv.append("--")
    argv += [str(script), "--batch", "8"]

    assert cli.main(argv) == OK
    assert captured["cmd"] == [sys.executable, str(script), "--batch", "8"]


@pytest.mark.parametrize("sip_exe", [
    "/usr/bin/python3",
    "/System/Library/Frameworks/Python.framework/Versions/3.9/bin/python3",
    "/Library/Developer/CommandLineTools/usr/bin/python3",
])
@pytest.mark.parametrize("prefix", [
    ["check"],
    ["record", "out.jsonl"],
    ["nan-origin"],
])
def test_py_auto_wrap_rejects_sip_python(tmp_path: Path, monkeypatch, capsys, sip_exe: str, prefix: list[str]):
    monkeypatch.chdir(tmp_path)
    script = tmp_path / "prog.py"
    script.write_text("pass\n", encoding="utf-8")
    monkeypatch.setattr(sys, "executable", sip_exe)

    assert cli.main([*prefix, str(script)]) == USAGE
    err = capsys.readouterr().err
    assert "SIP-protected" in err
    assert "-- .venv/bin/python" in err


@pytest.mark.parametrize("prefix", [
    ["check"],
    ["record", "out.jsonl"],
    ["nan-origin"],
])
def test_py_auto_wrap_rejects_missing_file(tmp_path: Path, monkeypatch, capsys, prefix: list[str]):
    monkeypatch.chdir(tmp_path)
    missing = tmp_path / "does_not_exist.py"

    assert cli.main([*prefix, str(missing)]) == USAGE
    err = capsys.readouterr().err
    assert "not found" in err and "does_not_exist.py" in err


def test_explicit_interpreter_passthrough(tmp_path: Path, monkeypatch):
    monkeypatch.chdir(tmp_path)
    script = tmp_path / "train.py"
    script.write_text("pass\n", encoding="utf-8")
    custom_py = tmp_path / "custom_python"
    custom_py.write_text("#!/bin/sh\n", encoding="utf-8")
    custom_py.chmod(0o755)

    captured: dict = {}

    def fake_record(cmd, out, a, snapshot=True):
        captured["cmd"] = list(cmd)
        return [], ProgramStatus(0)

    monkeypatch.setattr(cli, "_record", fake_record)
    monkeypatch.setattr(cli, "_analyze_and_print", lambda *args, **kwargs: analyze.Analysis())
    monkeypatch.setattr(cli, "ran_in", lambda _out: [])
    monkeypatch.setattr(cli, "coverage_warning", lambda _out, _n: None)
    monkeypatch.setattr(cli.doctor, "untested_warning", lambda: None)

    rc = cli.main(["check", "--allow-empty", "--out", str(tmp_path / "r.jsonl"), "--", str(custom_py), str(script)])
    assert rc == OK
    assert captured["cmd"] == [str(custom_py), str(script)]


# --------------------------------------------------------------------------- airlean init

def _action_yml_input_names() -> set[str]:
    text = (REPO / "action.yml").read_text(encoding="utf-8")
    inputs_block = text.split("\ninputs:\n", 1)[1].split("\noutputs:\n", 1)[0]
    return set(re.findall(r"^  ([a-z0-9-]+):$", inputs_block, re.M))


def _assert_generated_config_loads_for_all_commands(project_dir: Path, monkeypatch) -> None:
    cfg_file = project_dir / ".airlean.toml"
    assert cfg_file.is_file()
    monkeypatch.chdir(project_dir)
    for argv in (
        ["check", "-c", "pass"],
        ["analyze", "rec.jsonl"],
        ["kernel", "k.metal", "--list-kernels"],
        ["stream", "."],
    ):
        p = cli.build_parser()
        cfg = config.apply(p, argv)
        assert cfg is not None and cfg.path == cfg_file


@pytest.mark.parametrize(
    "setup_files, expected_kind, expected_frameworks, expected_cmd",
    [
        (
            {"pyproject.toml": '[project]\nname = "demo"\ndependencies = ["mlx>=0.25", "pytest"]\n'},
            "python",
            ("mlx", "pytest"),
            "pytest",
        ),
        (
            {"requirements.txt": "torch==2.5.0\nnumpy>=2\n", "train.py": "import torch\n"},
            "python",
            ("pytorch",),
            "python train.py",
        ),
        (
            {"Package.swift": "// swift-tools-version: 5.9\n"},
            "swift",
            (),
            ".build/debug/<YourTarget>",
        ),
        (
            {"App.xcodeproj/project.pbxproj": "// xcode\n"},
            "swift",
            (),
            "./build/Build/Products/Debug/<YourApp>",
        ),
        (
            {"CMakeLists.txt": "cmake_minimum_required(VERSION 3.20)\n"},
            "cmake",
            (),
            "./build/test",
        ),
        (
            {"shaders/add.metal": "kernel void add() {}\n"},
            "metal",
            (),
            "./run_kernels",
        ),
    ],
)
def test_init_detects_projects_and_generates_valid_config(
    tmp_path: Path,
    monkeypatch,
    capsys,
    setup_files: dict[str, str],
    expected_kind: str,
    expected_frameworks: tuple[str, ...],
    expected_cmd: str,
):
    for rel, content in setup_files.items():
        p = tmp_path / rel
        p.parent.mkdir(parents=True, exist_ok=True)
        p.write_text(content, encoding="utf-8")

    info = init_cmd.detect_project(tmp_path)
    assert info.kind == expected_kind
    assert info.frameworks == expected_frameworks
    assert info.suggested_command == expected_cmd

    rc = cli.main(["init", "--dir", str(tmp_path)])
    assert rc == OK
    out = capsys.readouterr().out
    assert ".airlean.toml" in out
    assert "next:" in out

    _assert_generated_config_loads_for_all_commands(tmp_path, monkeypatch)


def test_init_ci_matches_action_yml_and_respects_force(tmp_path: Path, monkeypatch, capsys):
    (tmp_path / "pyproject.toml").write_text('[project]\ndependencies = ["mlx", "pytest"]\n', encoding="utf-8")

    rc = cli.main(["init", "--ci", "--dir", str(tmp_path)])
    assert rc == OK
    out = capsys.readouterr().out
    assert ".airlean.toml" in out
    assert ".github/workflows/airlean.yml" in out

    _assert_generated_config_loads_for_all_commands(tmp_path, monkeypatch)

    wf = (tmp_path / ".github" / "workflows" / "airlean.yml").read_text(encoding="utf-8")
    assert "runs-on: macos-26" in wf
    assert "uses: actions/checkout@v7" in wf
    assert "uses: qwopqwop200/AIRLean@v1" in wf
    assert "security-events: write" in wf
    with_block = wf.split("        with:\n", 1)[1]
    wf_inputs = set(re.findall(r"^          ([a-z0-9-]+):", with_block, re.M))
    valid_inputs = _action_yml_input_names()
    assert wf_inputs, "expected inputs under `with:` in generated workflow"
    assert wf_inputs <= valid_inputs, f"unknown action.yml inputs: {wf_inputs - valid_inputs}"

    # Refuses to overwrite without --force
    (tmp_path / ".airlean.toml").write_text("# sentinel\n", encoding="utf-8")
    assert cli.main(["init", "--dir", str(tmp_path)]) == USAGE
    assert "refusing to overwrite" in capsys.readouterr().err
    assert (tmp_path / ".airlean.toml").read_text(encoding="utf-8") == "# sentinel\n"

    # Atomic refusal when only workflow exists and --ci is passed without --force
    (tmp_path / ".airlean.toml").unlink()
    assert cli.main(["init", "--ci", "--dir", str(tmp_path)]) == USAGE
    assert "airlean.yml" in capsys.readouterr().err
    assert not (tmp_path / ".airlean.toml").exists()

    # Overwrites cleanly with --force
    assert cli.main(["init", "--ci", "--force", "--dir", str(tmp_path)]) == OK
    _assert_generated_config_loads_for_all_commands(tmp_path, monkeypatch)


def test_init_rejects_missing_dir(tmp_path: Path, capsys):
    assert cli.main(["init", "--dir", str(tmp_path / "missing")]) == USAGE
    assert "not a directory" in capsys.readouterr().err


# --------------------------------------------------------------------------- airlean kernel --watch

def test_discover_watched_files_recursive_includes_missing_and_extra(tmp_path: Path):
    inc_dir = tmp_path / "include"
    extra_dir = tmp_path / "extras"
    inc_dir.mkdir()
    extra_dir.mkdir()

    shader = tmp_path / "k.metal"
    local_hdr = tmp_path / "common.h"
    nested_hdr = inc_dir / "nested.h"
    extra_file = extra_dir / "params.h"
    spec = tmp_path / "launch.json"

    shader.write_text('#include <metal_stdlib>\n#include "common.h"\n#include "later.h"\n', encoding="utf-8")
    local_hdr.write_text('#include "nested.h"\n#include "k.metal"\n', encoding="utf-8")  # intentional cycle
    nested_hdr.write_text("constant int X = 1;\n", encoding="utf-8")
    extra_file.write_text("constant int Y = 2;\n", encoding="utf-8")
    spec.write_text("{}\n", encoding="utf-8")

    watched = watch.discover_watched_files(
        shader,
        include_dirs=(inc_dir,),
        extra_paths=(extra_dir,),
        spec_path=spec,
    )
    assert shader.resolve() in watched
    assert local_hdr.resolve() in watched
    assert nested_hdr.resolve() in watched
    assert spec.resolve() in watched
    assert extra_file.resolve() in watched
    # Candidate paths for missing `#include "later.h"` are tracked so creating it triggers a rerun.
    assert (tmp_path / "later.h").resolve() in watched
    assert (inc_dir / "later.h").resolve() in watched


def test_watch_kernel_detects_changes_missing_include_and_recovers_from_errors(tmp_path: Path):
    shader = tmp_path / "k.metal"
    hdr = tmp_path / "defs.h"
    shader.write_text('#include "defs.h"\nkernel void k() {}\n', encoding="utf-8")

    fake_stats: dict[str, SimpleNamespace | None] = {
        str(shader.resolve()): SimpleNamespace(st_mtime_ns=100, st_size=40),
        str(hdr.resolve()): None,  # initially missing
    }

    def fake_stat(p: Path):
        val = fake_stats.get(str(p.resolve()))
        if val is None:
            raise FileNotFoundError(str(p))
        return val

    sleep_calls: list[float] = []

    def fake_sleep(interval: float) -> None:
        sleep_calls.append(interval)
        step = len(sleep_calls)
        if step == 1:
            # No change on poll 1 -> must NOT rerun
            pass
        elif step == 2:
            # Previously missing header appears -> MUST rerun
            fake_stats[str(hdr.resolve())] = SimpleNamespace(st_mtime_ns=200, st_size=12)
        elif step == 3:
            # Shader modified -> MUST rerun (triggers simulated compile error)
            fake_stats[str(shader.resolve())] = SimpleNamespace(st_mtime_ns=300, st_size=45)
        elif step == 4:
            # Shader fixed -> MUST rerun and recover
            fake_stats[str(shader.resolve())] = SimpleNamespace(st_mtime_ns=400, st_size=42)

    runs = 0

    def run_once() -> int:
        nonlocal runs
        runs += 1
        if runs == 3:
            raise UsageError("k.metal does not compile: syntax error")
        return OK

    stream = io.StringIO()
    rc = watch.watch_kernel(
        run_once,
        lambda: watch.discover_watched_files(shader),
        interval=0.25,
        stat_fn=fake_stat,
        sleep_fn=fake_sleep,
        max_cycles=5,
        stream=stream,
        time_fn=lambda: "12:00:00",
    )
    out = stream.getvalue()
    assert rc == OK
    assert runs == 4  # initial + header appeared + broken edit + fixed edit (poll 1 skipped)
    assert sleep_calls == [0.25, 0.25, 0.25, 0.25]
    assert "--- [12:00:00] changed: defs.h ---" in out
    assert "--- [12:00:00] changed: k.metal ---" in out
    assert "watch: k.metal does not compile: syntax error" in out


def test_watch_kernel_keyboard_interrupt_exits_ok(tmp_path: Path):
    shader = tmp_path / "k.metal"
    shader.write_text("kernel void k() {}\n", encoding="utf-8")

    runs = 0

    def run_once() -> int:
        nonlocal runs
        runs += 1
        return 1

    def interrupt_sleep(_interval: float) -> None:
        raise KeyboardInterrupt

    stream = io.StringIO()
    rc = watch.watch_kernel(
        run_once,
        [shader],
        interval=0.5,
        sleep_fn=interrupt_sleep,
        stream=stream,
    )
    assert runs == 1
    assert rc == OK


def test_watch_kernel_validates_interval_and_survives_tool_error(tmp_path: Path):
    shader = tmp_path / "k.metal"
    shader.write_text("kernel void k() {}\n", encoding="utf-8")

    with pytest.raises(UsageError):
        watch.watch_kernel(lambda: OK, [shader], interval=0.0, max_cycles=1)
    with pytest.raises(UsageError):
        watch.watch_kernel(lambda: OK, [shader], interval=-1.0, max_cycles=1)

    stream = io.StringIO()

    def failing_run():
        raise ToolError("metal compiler unavailable")

    rc = watch.watch_kernel(failing_run, [shader], interval=0.5, max_cycles=1, stream=stream)
    assert rc == TOOL
    assert "watch: metal compiler unavailable" in stream.getvalue()


def test_cli_kernel_watch_wires_watch_include_and_interval(tmp_path: Path, monkeypatch):
    shader = tmp_path / "k.metal"
    extra = tmp_path / "extra.h"
    shader.write_text("kernel void k() {}\n", encoding="utf-8")
    extra.write_text("constant int N = 4;\n", encoding="utf-8")

    captured: dict = {}

    def fake_watch_kernel(run_once, get_paths, *, interval=0.5, **kw):
        captured["interval"] = interval
        captured["paths"] = get_paths()
        return OK

    monkeypatch.setattr(watch, "watch_kernel", fake_watch_kernel)

    rc = cli.main([
        "kernel", str(shader),
        "--kernel", "k",
        "--grid", "8",
        "--threadgroup", "8",
        "--watch",
        "--watch-interval", "0.75",
        "--watch-include", str(extra),
    ])
    assert rc == OK
    assert captured["interval"] == 0.75
    assert shader.resolve() in captured["paths"]
    assert extra.resolve() in captured["paths"]


# --------------------------------------------------------------------------- parser & completions for init / mcp

def test_parser_and_completions_include_init_mcp_and_watch_include():
    p = cli.build_parser()
    sub = next(a for a in p._actions if isinstance(a, cli.argparse._SubParsersAction)).choices
    assert "init" in sub
    assert "mcp" in sub
    assert "read-only stdio MCP server" in (sub["mcp"].description or "")

    kn_args = p.parse_args(["kernel", "a.metal", "--watch"])
    assert kn_args.watch_interval == 0.5
    assert kn_args.watch_includes is None

    for shell in ("bash", "zsh", "fish"):
        script = cli.generate_completion(shell, p)
        assert "init" in script
        assert "mcp" in script
        assert "watch-include" in script
