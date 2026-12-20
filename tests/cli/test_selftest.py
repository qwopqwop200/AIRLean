"""`airlean selftest` with a stubbed gate: the cases it runs,
its exit status (the gate's), and the --share summary, which names no path or user. GPU-free."""
import getpass
import os

import pytest

from airlean import cli
from airlean.dev import bench
from airlean.errors import FINDINGS, OK, TOOL
from airlean.tools import doctor, selftest

MANIFEST = {"airlean": "0123456789ab", "python": "3.12.7", "macos": "27.2 (26B123)",
            "gpu": "Apple M4 Pro, 20 GPU cores", "llama.cpp": "missing",
            "venv:mlx0324": "python 3.12.7 mlx 0.32.4 torch 2.9.1 numpy 2.5.5", "venv:mlx0325": "missing"}
GATE_OUT = ["environment: {}", "K1: unchanged (1 s)", "B-mlx4772: changed (3 s)", "  launch x: tier",
            "B-mlx4772/fixture: unchanged (0 s)", "C-regress-mlx-softmax_rows: FAILED (1 s): error: bench status error",
            "4 case(s): 1 could not run ['C-regress-mlx-softmax_rows']; 1 differ from the committed snapshots"]


@pytest.fixture(autouse=True)
def _no_private_bugs(monkeypatch):
    monkeypatch.setenv("AIRLEAN_PRIVATE_BUGS", "")


@pytest.fixture
def gate(monkeypatch):
    """The gate stubbed: records the cases it was given and answers with GATE_OUT and `code`."""
    calls = []
    state = {"code": FINDINGS, "manifest": MANIFEST}
    monkeypatch.setattr(selftest, "run_gate", lambda cases: calls.append(cases) or (state["code"], GATE_OUT))
    monkeypatch.setattr(bench, "manifest", lambda: dict(state["manifest"]))
    monkeypatch.setattr(doctor, "device", lambda: ("Apple M4 Pro", "Apple9"))
    monkeypatch.setattr(doctor, "toolchain", lambda: doctor.Check(doctor.OK, "Metal toolchain", "Apple metal version 1"))
    return calls, state


def test_default_runs_the_mlx_0324_cases(gate):
    calls, state = gate
    assert cli.main(["selftest"]) == FINDINGS
    (cases,) = calls
    ids = {c.id: c.venv for c in bench.registry()}
    assert cases and {ids[c] for c in cases} == {"mlx0324"} and "B-mlx4772/fixture" in cases
    state["code"] = OK
    assert cli.main(["selftest", "--full"]) == OK and calls[1] == []


def test_default_needs_mlx_0324(gate, capfd):
    calls, state = gate
    state["manifest"] = dict(MANIFEST, **{"venv:mlx0324": "python 3.12.7 mlx 0.32.5"})
    assert cli.main(["selftest"]) == TOOL and calls == []
    assert "needs mlx==0.32.4" in capfd.readouterr().err


def test_share_summary(gate, capfd):
    assert cli.main(["selftest", "--share"]) == FINDINGS
    out = capfd.readouterr().out
    block = out[out.index("```"):]
    assert "chip: Apple M4 Pro, 20 GPU cores, GPU family Apple9" in block
    assert "macOS: 27.2 (26B123)" in block and "Metal toolchain: Apple metal version 1" in block
    assert "interpreter: python 3.12.7 mlx 0.32.4 torch 2.9.1 numpy 2.5.5" in block
    assert "4 cases: 2 pass, 1 differ, 1 could not run" in block
    assert "differ: B-mlx4772\n" in block and "could not run: C-regress-mlx-softmax_rows\n" in block
    for private in (os.path.expanduser("~"), os.getcwd(), getpass.getuser()):
        assert private not in block


def test_without_the_repository_runs_wheel_selftest(monkeypatch, tmp_path, capfd):
    monkeypatch.setattr(selftest, "GATE", tmp_path / "gpu_gate.py")
    monkeypatch.setattr(cli, "host_environment", lambda: {
        "airlean_commit": "abc123", "gpu": "Apple M4 Pro",
        "macos": "27.2", "macos_build": "26B123",
    })
    monkeypatch.setattr(doctor, "run", lambda with_probes=False: OK)
    monkeypatch.setattr(doctor, "device", lambda: ("Apple M4 Pro", "Apple9"))
    monkeypatch.setattr(doctor, "toolchain", lambda: doctor.Check(doctor.OK, "Metal toolchain", "Apple metal version 1"))
    ran = []
    monkeypatch.setattr(selftest, "_run_wheel_case",
                        lambda prog, expect: ran.append((prog.stem, expect)) or ("pass", ""))
    assert selftest.run(share=True) == OK
    assert ("metal_oob", True) in ran and ("metal_oob_fixed", False) in ran
    out = capfd.readouterr().out
    assert "metal_oob: pass" in out and "metal_oob_fixed: pass" in out
    block = out[out.index("```"):]
    assert "chip: Apple M4 Pro" in block and "pass, 0 differ, 0 could not run" in block
    for private in (os.path.expanduser("~"), os.getcwd(), getpass.getuser()):
        assert private not in block


def test_a_gate_that_crashes_is_a_tool_failure(monkeypatch, capfd):
    """Python exits 1 on a traceback, the gate's code for "a verdict differs": without a case
    that differs, exit 1 is a crash (4)."""
    monkeypatch.setattr(selftest, "run_gate", lambda cases: (FINDINGS, ["environment: {}", "Traceback ..."]))
    monkeypatch.setattr(bench, "manifest", lambda: dict(MANIFEST))
    assert cli.main(["selftest"]) == TOOL
    assert "the gate ended with exit 1 but no case differs" in capfd.readouterr().err
