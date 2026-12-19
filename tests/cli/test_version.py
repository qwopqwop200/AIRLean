"""airlean --version and airlean.__version__; reports carry it
(tests/cli/test_cli_coverage.py)."""
import importlib.metadata
import tomllib
from pathlib import Path

import pytest

import airlean
from airlean import cli

PYPROJECT = tomllib.loads((Path(__file__).parents[2] / "pyproject.toml").read_text())["project"]["version"]


def test_version_flag(capsys):
    with pytest.raises(SystemExit) as e:
        cli.main(["--version"])
    assert e.value.code == 0 and capsys.readouterr().out == f"airlean {airlean.__version__}\n"


def test_version_from_package_metadata(monkeypatch):
    monkeypatch.setattr(importlib.metadata, "version", lambda name: "9.8.7" if name == "airlean" else None)
    assert airlean._version() == "9.8.7"


def test_version_of_a_checkout_without_install(monkeypatch):
    def missing(name):
        raise importlib.metadata.PackageNotFoundError(name)
    monkeypatch.setattr(importlib.metadata, "version", missing)
    assert airlean._version() == PYPROJECT
