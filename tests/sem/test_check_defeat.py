"""Programs built to defeat coverage, each through the command line in a
subprocess, with the exit code of docs/usage.md#exit-codes and the note that explains it: a crash, a
kill, the time limit, child processes, a late-loaded recorder, an empty run, a run of Apple code
only, a damaged recording. The GPU work is a small MLX launch (the tool's own venv)."""
from __future__ import annotations

import os
import shutil
import subprocess
import sys

import pytest
from test_check_recall import run_cli

from airlean.errors import FINDINGS, OK, TOOL, UNTRUSTED

pytestmark = pytest.mark.gpu

GPU = "import mlx.core as mx\nmx.eval(mx.arange(1024, dtype=mx.float32) + 1); mx.synchronize()\n"
UNTRUSTED_NOTE = "run not trustworthy: "


def check(tmp_path, *args, code, env=None):
    """`airlean check --json - [ARGS] -c CODE`: (exit code, findings document, stderr)."""
    if "import mlx" in code:
        pytest.importorskip("mlx")
    if "import torch" in code:
        pytest.importorskip("torch")
    rc, doc, err = run_cli(["check", "--out", str(tmp_path / "rec.jsonl"), "--json", "-", *args,
                            "-c", code], env=env and {**os.environ, **env})
    assert doc is not None and doc["exit_code"] == rc, err[-2000:]
    return rc, doc, err


def _noted(doc, err, text):
    """`text` is in a note of the findings document and on its `airlean:` line on stderr."""
    assert any(text in n for n in doc["notes"]), doc["notes"]
    assert any(line.startswith("airlean: ") and text in line for line in err.splitlines()), err[-2000:]


@pytest.mark.parametrize("ending, note", [
    ("import ctypes; ctypes.string_at(0)", "the program was killed by signal 11 (SIGSEGV)"),
    ("import os; os.abort()", "the program was killed by signal 6 (SIGABRT)"),
    ("raise RuntimeError('boom')", "the program exited with status 1"),
    ("import os, signal; os.kill(os.getpid(), signal.SIGKILL)", "the program was killed by signal 9 (SIGKILL)"),
], ids=["segfault", "abort", "exception", "sigkill"])
def test_program_that_fails_after_gpu_work(tmp_path, ending, note):
    rc, doc, err = check(tmp_path, code=GPU + ending)
    assert rc == UNTRUSTED and doc["coverage"]["launches"] >= 1
    _noted(doc, err, UNTRUSTED_NOTE + note)
    if "SIGKILL" in note:       # uncatchable: the recorder wrote no exit/crash line either
        _noted(doc, err, "has no exit line (it crashed, was killed or its recording was cut)")
    elif "signal" in note:      # catchable crash signal: recorder writes a structured crash event
        sig = note.split("(")[-1].rstrip(")")
        _noted(doc, err, f"crashed ({sig}): partial recording")


def test_a_finding_wins_over_a_crash(tmp_path):
    """Exit 1, not 3: a GPU bug can be what crashed the program; the note is still printed."""
    from airlean.dev.workloads_mlx import PRELUDE, WORKLOADS
    bug = PRELUDE + dict((n, c) for n, _, c in WORKLOADS)["cumsum_sliced_axis"]     # mlx#4430
    rc, doc, err = check(tmp_path, code=bug + "\nimport os; os.kill(os.getpid(), 9)\n")
    assert rc == FINDINGS
    _noted(doc, err, UNTRUSTED_NOTE + "the program was killed by signal 9 (SIGKILL)")


def test_timeout(tmp_path):
    rc, doc, err = check(tmp_path, "--timeout", "10", code=GPU + "import time; time.sleep(600)\n")
    assert rc == UNTRUSTED and doc["coverage"]["launches"] >= 1     # what was recorded is analysed
    _noted(doc, err, UNTRUSTED_NOTE + "the program was stopped at the time limit (--timeout 10 s)")


def child(how=""):
    """The program does GPU work, then starts a child Python that does the same."""
    return GPU + f"import subprocess, sys\nsubprocess.run([sys.executable, '-c', {GPU!r}]{how}, check=True)\n"


def test_child_processes(tmp_path):
    """MTLREC_CHILDREN=all (default) records the child; with none its GPU work is left out on
    purpose: the coverage block names it and the run stays trustworthy (docs/usage.md)."""
    rc, doc, _ = check(tmp_path, code=child())
    assert rc == OK and doc["notes"] == [] and doc["coverage"]["recorder"] == []
    rc, alone, _ = check(tmp_path, code=child(), env={"MTLREC_CHILDREN": "none"})
    assert rc == OK and alone["notes"] == []
    assert alone["coverage"]["recorder"][0].startswith("child processes left out by MTLREC_CHILDREN")
    assert doc["coverage"]["launches"] == 2 * alone["coverage"]["launches"] > 0


def test_child_without_the_recorder(tmp_path):
    """A child started with an environment of its own runs without the recorder: exit 3."""
    rc, doc, err = check(tmp_path, code=child(", env={}"))
    assert rc == UNTRUSTED
    _noted(doc, err, "child processes ran without the recorder, so their GPU work was not recorded")


def test_late_loaded_recorder(tmp_path):
    """The program used Metal before it dlopen'd the recorder (not inserted at launch): what it
    recorded is analysed, and the run is not trustworthy."""
    pytest.importorskip("mlx")
    from airlean.record.recorder import ensure_built
    rec = tmp_path / "late.jsonl"
    code = GPU + "import ctypes; ctypes.CDLL(sys.argv[1])\n" + GPU
    env = {k: v for k, v in os.environ.items() if not k.startswith(("DYLD_", "MTLREC_"))}
    subprocess.run([sys.executable, "-c", "import sys\n" + code, str(ensure_built())], check=True,
                   env={**env, "MTLREC_OUT": str(rec)}, capture_output=True, timeout=120)
    rc, doc, err = run_cli(["analyze", str(rec), "--json", "-"])
    assert rc == UNTRUSTED and doc["coverage"]["launches"] >= 1
    _noted(doc, err, "the recorder was loaded after the program started")


def test_empty_run(tmp_path):
    rc, doc, err = check(tmp_path, code="print('no GPU work')")
    assert rc == UNTRUSTED
    _noted(doc, err, UNTRUSTED_NOTE + "nothing was recorded (--allow-empty accepts that)")
    rc, doc, _ = check(tmp_path, "--allow-empty", code="print('no GPU work')")
    assert rc == OK and doc["notes"] == []


def test_apple_code_only(tmp_path):
    """A PyTorch matmul runs MPS kernels only: Apple code, not analysed without --apple-air."""
    rc, doc, err = check(tmp_path, code="import torch\na = torch.ones(64, 64, device='mps')\n"
                                        "b = a @ a; torch.mps.synchronize()\n")
    assert rc == UNTRUSTED and doc["coverage"]["full"] == 0
    _noted(doc, err, "recorded launches was analysed; most are Apple code, analysed only with --apple-air")


def test_metal4_ml_encoder_is_not_recorded(tmp_path):
    """Metal 4 compute is recorded (a queue alone notes nothing); a Metal 4 machine-learning
    encoder is not, and makes the run untrusted."""
    import Metal
    if not hasattr(Metal.MTLCreateSystemDefaultDevice(), "newMTL4CommandQueue"):
        pytest.skip("Metal 4 device required")
    rc, doc, err = check(tmp_path, code=GPU + "import Metal\n"
                                              "Metal.MTLCreateSystemDefaultDevice().newMTL4CommandQueue()\n")
    assert rc == OK and doc["coverage"]["full"] >= 1, err[-2000:]
    rc, doc, err = check(tmp_path, code=GPU + "import Metal\n"
                         "dev = Metal.MTLCreateSystemDefaultDevice()\n"
                         "cb = dev.newCommandBuffer(); cb.beginCommandBufferWithAllocator_(dev.newCommandAllocator())\n"
                         "e = cb.machineLearningCommandEncoder()\n"
                         "e is not None and e.endEncoding(); cb.endCommandBuffer()\n")
    assert rc == UNTRUSTED and doc["coverage"]["full"] >= 1
    _noted(doc, err, "MTL4MachineLearningCommandEncoder (its GPU work is not recorded)")


@pytest.fixture(scope="module")
def recording(tmp_path_factory):
    """A recording of two separate MLX launches, made by `airlean record`."""
    pytest.importorskip("mlx")
    rec = tmp_path_factory.mktemp("rec") / "r.jsonl"
    r = subprocess.run([sys.executable, "-m", "airlean.cli", "record", str(rec), "-c", GPU + GPU],
                       capture_output=True, text=True, timeout=120)
    assert r.returncode == OK, r.stderr
    return rec


def _damaged(recording, tmp_path, damage):
    d = tmp_path / "rec"
    shutil.copytree(recording.parent, d)
    rec = d / recording.name
    lines = rec.read_bytes().splitlines(keepends=True)
    assert len(lines) >= 2
    rec.write_bytes(damage(lines))
    return run_cli(["analyze", str(rec), "--json", "-"])


def test_truncated_recording(recording, tmp_path):
    """Cut inside the last dispatch line: the torn line is dropped and its seq is missing."""
    rc, doc, err = _damaged(recording, tmp_path, lambda ls: b"".join(ls[:-1]) + ls[-1][:len(ls[-1]) // 2])
    assert rc == UNTRUSTED
    _noted(doc, err, "dispatch line(s) of process")


def test_garbled_recording(recording, tmp_path):
    """A line that is not JSON before the last line: the recording is damaged, exit 4."""
    rc, doc, err = _damaged(recording, tmp_path, lambda ls: b"garbage\n" + b"".join(ls[1:]))
    assert rc == TOOL and doc is None
    assert "airlean: tool failure: corrupt recording" in err, err[-2000:]
