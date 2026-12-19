"""`.airlean.toml` monorepo upward discovery, `--config`/`--no-config`,
`[kernel]`/`[stream]` section wiring, and `airlean completion {bash,zsh,fish}`."""
from __future__ import annotations

from pathlib import Path

import pytest

from airlean import cli
from airlean.engine import config
from airlean.errors import OK, USAGE


def test_monorepo_upward_discovery_skips_plain_pyproject(tmp_path: Path, monkeypatch):
    """Subpackage with a plain `pyproject.toml` (no `[tool.airlean]`) inherits root `.airlean.toml`."""
    root = tmp_path / "repo"
    sub = root / "packages" / "kernels"
    sub.mkdir(parents=True)
    (root / ".airlean.toml").write_text('fail-on = "confirmed"\n[kernel]\nno-gpu = true\nstd = "metal3.2"\n')
    (sub / "pyproject.toml").write_text('[project]\nname = "kernels"\n')

    found = config.find(sub)
    assert found is not None
    path, tbl = found
    assert path == root / ".airlean.toml"
    assert tbl["fail-on"] == "confirmed"

    # Apply `[kernel]` section defaults when running from subpackage
    monkeypatch.chdir(sub)
    p = cli.build_parser()
    cfg = config.apply(p, ["kernel", "foo.metal", "--list-kernels"])
    assert cfg is not None and cfg.path == root / ".airlean.toml"
    args = p.parse_args(["kernel", "foo.metal", "--list-kernels"])
    assert args.no_gpu is True
    assert args.std == "metal3.2"

    # `--no-config` suppresses discovery
    p2 = cli.build_parser()
    assert config.apply(p2, ["kernel", "--no-config", "foo.metal", "--list-kernels"]) is None
    args2 = p2.parse_args(["kernel", "--no-config", "foo.metal", "--list-kernels"])
    assert args2.no_gpu is False and args2.std is None


def test_explicit_config_flag_and_stream_section(tmp_path: Path):
    custom = tmp_path / "custom.toml"
    custom.write_text(
        'fail-on = "confirmed"\n'
        '[stream]\n'
        'pattern = "seg_*.jsonl"\n'
        'no-gpu = true\n'
    )
    p = cli.build_parser()
    cfg = config.apply(p, ["stream", str(tmp_path), "--config", str(custom)])
    assert cfg is not None and cfg.path == custom
    args = p.parse_args(["stream", str(tmp_path), "--config", str(custom)])
    assert args.pattern == "seg_*.jsonl"
    assert args.no_gpu is True

    # Missing explicit --config is a UsageError (exit 2)
    assert cli.main(["stream", str(tmp_path), "--config", str(tmp_path / "missing.toml")]) == USAGE


@pytest.mark.parametrize("shell, marker", [
    ("bash", "_airlean_complete"),
    ("zsh", "#compdef airlean"),
    ("fish", "complete -c airlean"),
])
def test_shell_completion_outputs(shell: str, marker: str, capsys):
    rc = cli.main(["completion", shell])
    assert rc == OK
    out = capsys.readouterr().out
    assert marker in out
    for sub in ("check", "analyze", "kernel", "prove", "diff", "stream", "completion"):
        assert sub in out
    assert "--no-config" in out or "no-config" in out
    assert "--list-kernels" in out or "list-kernels" in out
