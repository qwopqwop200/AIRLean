"""Tests for signal/CLI interval recording (`airlean rec rotate PID` / SIGUSR1 -> mtlrec_rotate)."""
from __future__ import annotations

import os
import subprocess
import sys
import time
from pathlib import Path

import pytest

from airlean import cli
from airlean.dispatch import load_jsonl
from airlean.record.recorder import ensure_built, recorder_env
from airlean.record.validate import validate

_SERVER_SCRIPT = """
import sys
import mlx.core as mx

def run_req(tag: str, n: int):
    x = mx.arange(n, dtype=mx.float32)
    y = mx.sin(x) + 1.0
    mx.eval(y)
    mx.synchronize()
    print(f"DONE {tag}", flush=True)

print("READY", flush=True)
for line in sys.stdin:
    parts = line.strip().split()
    if not parts:
        continue
    if parts[0] == "QUIT":
        break
    run_req(parts[0], int(parts[1]))
"""


def test_rec_rotate_usage_errors():
    assert cli.main(["rec", "rotate", "0"]) == 2
    assert cli.main(["rec", "rotate", "99999999"]) == 2
    assert cli.main(["rec", "rotate", str(os.getpid()), "--to", "/tmp/next.jsonl"]) == 2


def _wait_meta_exit(rec: Path, timeout: float = 5.0) -> bool:
    import json
    meta = Path(f"{rec}.meta.jsonl")
    deadline = time.monotonic() + timeout
    while time.monotonic() < deadline:
        if meta.is_file():
            for line in meta.read_text(encoding="utf-8", errors="ignore").splitlines():
                line = line.strip()
                if not line:
                    continue
                try:
                    if json.loads(line).get("phase") == "exit":
                        return True
                except ValueError:
                    pass
        time.sleep(0.05)
    return False


def _wait_file_exists(p: Path, timeout: float = 5.0) -> bool:
    deadline = time.monotonic() + timeout
    while time.monotonic() < deadline:
        if p.is_file():
            return True
        time.sleep(0.05)
    return False


@pytest.mark.gpu
def test_server_interval_recording_rotate_live(tmp_path: Path):
    """Capture a single request window from a live long-running Metal server via `airlean rec rotate`."""
    dylib = ensure_built()
    base = tmp_path / "server.jsonl"
    req_seg = tmp_path / "req2.jsonl"
    env = recorder_env(base, os.environ.copy(), dylib=dylib, snapshot=True)

    proc = subprocess.Popen(
        [sys.executable, "-c", _SERVER_SCRIPT],
        stdin=subprocess.PIPE,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        text=True,
        env=env,
    )
    try:
        assert proc.stdout is not None and proc.stdin is not None
        assert proc.stdout.readline().strip() == "READY"

        # Request 1 lands in server.jsonl
        proc.stdin.write("req1 16\n")
        proc.stdin.flush()
        assert proc.stdout.readline().strip() == "DONE req1"

        # Rotate into explicit req2.jsonl before Request 2
        assert cli.main(["rec", "rotate", str(proc.pid), "--recording", str(base), "--to", str(req_seg)]) == 0
        assert _wait_meta_exit(base), "server.jsonl did not receive exit line after rotate"
        assert _wait_file_exists(Path(f"{req_seg}.meta.jsonl")), "req2.jsonl.meta.jsonl was not created"

        # Request 2 lands in req2.jsonl
        proc.stdin.write("req2 32\n")
        proc.stdin.flush()
        assert proc.stdout.readline().strip() == "DONE req2"

        # Auto-numbered rotate (server.seg1.jsonl) closes req2.jsonl while server keeps running!
        assert cli.main(["rec", "rotate", str(proc.pid)]) == 0
        assert _wait_meta_exit(req_seg), "req2.jsonl did not receive exit line after second rotate"
        assert _wait_file_exists(tmp_path / "server.seg1.jsonl.meta.jsonl")

        # Validate and analyse req2.jsonl while server is STILL running
        v = validate(str(req_seg))
        assert not v.problems and not v.gaps, (v.problems, v.gaps)
        ds = load_jsonl(str(req_seg))
        assert len(ds) >= 1
        assert cli.main(["analyze", str(req_seg), "--no-gpu"]) == 0

        proc.stdin.write("QUIT\n")
        proc.stdin.flush()
        proc.wait(timeout=10)
    finally:
        if proc.poll() is None:
            proc.kill()
            proc.wait(timeout=5)


@pytest.mark.gpu
def test_recorder_truncates_torn_trailing_line_before_appending(tmp_path: Path):
    """H11: if a prior writer crashed mid-line leaving no trailing newline, the next recorder
    append truncates back to the last complete line instead of fusing JSON objects together."""
    import json

    dylib = ensure_built()
    rec = tmp_path / "torn_tail.jsonl"
    meta = Path(f"{rec}.meta.jsonl")
    # Seed a valid line followed by a torn non-newline-terminated fragment
    meta.write_text('{"phase":"note","what":"seed","pid":1,"epoch":1}\n{"phase":"torn_partial', encoding="utf-8")
    env = recorder_env(rec, os.environ.copy(), dylib=dylib, snapshot=True)
    prog = "import mlx.core as mx\nx = mx.arange(8, dtype=mx.float32)\nmx.eval(x + 1.0)\nmx.synchronize()\n"
    r = subprocess.run([sys.executable, "-c", prog], env=env, capture_output=True, text=True, timeout=60)
    assert r.returncode == 0, r.stderr
    lines = [ln for ln in meta.read_text(encoding="utf-8").splitlines() if ln.strip()]
    # Every single line in meta.jsonl must parse cleanly as a JSON object (no fused torn line!)
    parsed = [json.loads(ln) for ln in lines]
    assert parsed[0]["what"] == "seed"
    assert any(p.get("phase") == "start" for p in parsed)
    assert any(p.get("phase") == "exit" for p in parsed)


def test_rotated_note_is_recorded_in_meta_images_and_coverage_notes(tmp_path: Path):
    """R2: a `{"phase":"note","what":"rotated","path":...}` line is treated like `airlean:rotated`."""
    import json

    from airlean.record import reader as recording

    rec = tmp_path / "seg0.jsonl"
    rec.write_text("", encoding="utf-8")
    Path(f"{rec}.meta.jsonl").write_text(
        json.dumps({"pid": 42, "epoch": 1, "phase": "start", "format": "airlean-recording",
                    "format_version": "2.5", "dispatches": 0, "command_buffers": 0}) + "\n"
        + json.dumps({"pid": 42, "epoch": 1, "phase": "note", "what": "rotated",
                      "path": str(tmp_path / "seg1.jsonl")}) + "\n"
        + json.dumps({"pid": 42, "epoch": 1, "phase": "exit", "dispatches": 0, "command_buffers": 0}) + "\n",
        encoding="utf-8",
    )
    imgs = recording.meta_images(str(rec), [])
    assert imgs[(42, 1)]["rotated"] == [str(tmp_path / "seg1.jsonl")]
    notes = recording.recorder_notes(imgs, recording.recorder_counts([], imgs))
    assert any("seg1.jsonl" in n for n in notes)


@pytest.mark.gpu
def test_recorder_preserves_python_sigint_handler_and_keyboard_interrupt(tmp_path: Path):
    """B7: recording leaves SIGINT untouched so Python installs default_int_handler and Ctrl-C
    runs KeyboardInterrupt / finally blocks instead of reporting a crash."""
    dylib = ensure_built()
    rec = tmp_path / "sigint.jsonl"
    env = recorder_env(rec, os.environ.copy(), dylib=dylib, snapshot=True)
    prog = (
        "import os, signal\n"
        "assert signal.getsignal(signal.SIGINT) is signal.default_int_handler, signal.getsignal(signal.SIGINT)\n"
        "fin = False\n"
        "try:\n"
        "    os.kill(os.getpid(), signal.SIGINT)\n"
        "except KeyboardInterrupt:\n"
        "    print('CAUGHT_KI', flush=True)\n"
        "finally:\n"
        "    fin = True\n"
        "    print('FINALLY_OK', flush=True)\n"
        "assert fin\n"
    )
    r = subprocess.run([sys.executable, "-c", prog], env=env, capture_output=True, text=True, timeout=30)
    assert r.returncode == 0, r.stdout + r.stderr
    assert "CAUGHT_KI" in r.stdout and "FINALLY_OK" in r.stdout
    meta_text = Path(f"{rec}.meta.jsonl").read_text(encoding="utf-8")
    assert '"phase":"crashed"' not in meta_text

