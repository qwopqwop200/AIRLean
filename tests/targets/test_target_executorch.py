"""Tests for `airlean.targets.executorch` (ExecuTorch Metal target driver)."""
from __future__ import annotations

from pathlib import Path

import pytest

from airlean.targets import executorch


def test_find_metal_test_script_locations(tmp_path: Path):
    # Direct tests/run_metal_test.sh
    r1 = tmp_path / "repo1"
    s1 = r1 / "tests" / "run_metal_test.sh"
    s1.parent.mkdir(parents=True)
    s1.write_text("#!/bin/bash\nexit 0\n", encoding="utf-8")
    assert executorch.find_metal_test_script(r1) == s1
    assert executorch.find_metal_test_script(s1) == s1

    # backends/apple/metal/tests/run_metal_test.sh
    r2 = tmp_path / "repo2"
    s2 = r2 / "backends" / "apple" / "metal" / "tests" / "run_metal_test.sh"
    s2.parent.mkdir(parents=True)
    s2.write_text("#!/bin/bash\nexit 0\n", encoding="utf-8")
    assert executorch.find_metal_test_script(r2) == s2

    with pytest.raises(FileNotFoundError):
        executorch.find_metal_test_script(tmp_path / "empty")


def test_script_argv_and_missing_args():
    assert executorch.script_argv(Path("/tmp/run_metal_test.sh"), ["-k", "conv"]) == [
        "/bin/bash",
        "/tmp/run_metal_test.sh",
        "-k",
        "conv",
    ]
    assert executorch.main(["--no-analyze"]) == 2


def test_main_flow_and_logging(monkeypatch, tmp_path: Path):
    monkeypatch.setattr(executorch, "OUT", tmp_path)
    script = tmp_path / "tests" / "run_metal_test.sh"
    script.parent.mkdir(parents=True)
    script.write_text("#!/bin/bash\nexit 0\n", encoding="utf-8")

    monkeypatch.setattr(
        executorch,
        "record_script",
        lambda sc, root, **kw: {
            "run": "run_metal_test",
            "script": str(sc),
            "dispatches": 5,
            "kernels": 2,
            "program_ok": True,
            "program": "exited with status 0",
            "secs": 0.2,
        },
    )
    monkeypatch.setattr(
        executorch,
        "analyze_recording",
        lambda root, **kw: {
            "run": "run_metal_test",
            "dispatches": 5,
            "analysed": 2,
            "kernels": 2,
            "bugs": 0,
            "stats": {"sem:analyzed": 2},
            "tiers": {},
            "not_analysed": [],
            "secs": 0.3,
        },
    )
    rc = executorch.main(["--src", str(tmp_path), "--tag", "smoke", "--", "-k", "add"])
    assert rc == 0
    log = (tmp_path / "targets" / "executorch" / "smoke" / "driver.log").read_text(encoding="utf-8")
    assert '"run_metal_test"' in log
