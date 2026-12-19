"""End-to-end recall through `airlean check`: every `san` case of the
benchmark (airlean/dev/bench.py) runs as a program file through the command line itself, in a
subprocess, as a user would run it:

    airlean check --json - -- <library venv python> prog.py

A bug case must exit 1 with a CONFIRMED/DEFINITE finding of the case's kind (and kernel, and
stage when the case names them; bench.judge_findings decides), except the cases of LEAN_GAP,
whose finding is SUSPECT (exit 0) because Lean's witness replay cannot check it. A control (the
same program on a library version where the bug is fixed, or a regress control workload) must have no
CONFIRMED/DEFINITE finding and exit 0, except the PyTorch 2.9.1 controls (apple_only): there
every launch is an MPS kernel (Apple code, analysed only with --apple-air), so they exit 3
("none of the recorded launches was analysed"); the bench reports them "not-analysed".

The bench runs the same programs through `record` and `run_pipeline` directly; this module
covers what `check` adds on top (its snapshot dedupe, its time limits, the per-run canaries,
the exit code).

Cases run in the venv the bench names (bench.VENVS); a missing venv skips its cases.
"""
from __future__ import annotations

import json
import subprocess
import sys
from pathlib import Path

import pytest

from airlean.dev import bench
from airlean.errors import FINDINGS, OK, UNTRUSTED

pytestmark = pytest.mark.gpu

# cases that took more than ~30 s through `check` on an M-series laptop
SLOW = {"B-mlx4653", "B-mlx4807", "B-torch207900"}
# bug cases whose findings Lean's witness replay cannot check: SUSPECT only, exit 0; a DEFINITE
# again fails: drop the entry. None left
LEAN_GAP: set = set()


def apple_only(c) -> bool:
    """The san controls on PyTorch 2.9.1 run only MPS kernels (Apple code)."""
    return c.control and c.venv == "torch291"


def run_cli(args, *, env=None, timeout=900) -> tuple:
    """`airlean ARGS` in a subprocess, with `--json -` among ARGS: (exit code, findings
    document or None, stderr). The findings file `check` saves under out/results is deleted."""
    r = subprocess.run([sys.executable, "-m", "airlean.cli", *args], capture_output=True, text=True,
                       env=env, timeout=timeout)
    for line in r.stderr.splitlines():
        if line.startswith("findings: "):
            Path(line[len("findings: "):]).unlink(missing_ok=True)
    return r.returncode, json.loads(r.stdout) if r.stdout.strip() else None, r.stderr


def _param(c):
    marks = [pytest.mark.corpus(bench.VENVS[c.venv])] + ([pytest.mark.slow] if c.id in SLOW else [])
    return pytest.param(c, id=f"{c.venv}-{c.id}", marks=marks)


SAN = [_param(c) for c in sorted((c for c in bench.registry() if c.path == "san"),
                                 key=lambda c: (c.venv, c.id))]


@pytest.mark.parametrize("case", SAN)
def test_check_finds_the_bench_bug(case, tmp_path):
    prog = tmp_path / "prog.py"
    prog.write_text(case.params["code"])
    code, doc, err = run_cli(["check", "--out", str(tmp_path / "rec.jsonl"), "--json", "-", "--",
                              bench.VENVS[case.venv], str(prog)])
    assert doc is not None, err[-2000:]
    assert doc["exit_code"] == code
    bugs = [(f["tier"], f["kind"], f["kernel"]) for f in doc["findings"]
            if f["tier"] in ("confirmed", "definite")]
    if case.control:
        assert (code, bugs) == (UNTRUSTED if apple_only(case) else OK, []), (doc["notes"], err[-2000:])
        if apple_only(case):
            assert doc["coverage"]["full"] == 0 and "most are Apple code" in doc["notes"][0]
        return
    status, _, _, _ = bench.judge_findings(case, doc["findings"], analysed=True)
    want = (OK, bench.SUSPECT_ONLY) if case.id in LEAN_GAP else (FINDINGS, bench.DETECTED)
    assert (code, status) == want, (case.params["kinds"], case.params["kernel"], bugs, err[-2000:])
