"""The GPU worker protocol of airlean.gpu.runner (run_worker, the request file), GPU-free:
the workers here are stand-ins that never touch Metal."""
from __future__ import annotations

import os

from airlean.gpu import runner


def test_a_worker_that_dies_mid_answer(tmp_path):
    """Bytes that are not UTF-8 on stderr and a half-written answer: the caller gets the
    process and no answer (it used to raise UnicodeDecodeError or JSONDecodeError)."""
    (tmp_path / "airlean_test_badworker.py").write_text(
        "import sys\n"
        "sys.stderr.buffer.write(b'Invalid store \\xff\\xfe\\n')\n"
        "open(sys.argv[2], 'w').write('{\"status\": ')\n"
        "sys.exit(6)\n")
    env = runner.worker_env(PYTHONPATH=str(tmp_path) + os.pathsep + os.environ.get("PYTHONPATH", ""))
    p, resp = runner.run_worker("airlean_test_badworker", {}, 60, env)
    assert resp is None and p.returncode == 6 and "Invalid store �" in p.stderr


def test_request_round_trip():
    """The request file of a run_on_gpu worker holds the dispatch as Dispatch.to_json wrote it
    and the input overrides; the worker reads back the same launch."""
    import json

    from airlean.dispatch import BufferBinding, BytesBinding, Dispatch
    d = Dispatch(kernel="k", source="kernel void k() {}", grid=(3, 1, 1), seq=5,
                 buffers=[BufferBinding(0, 8, buffer_id="b", data=bytes(range(8)), data_valid=True)],
                 bytes_args=[BytesBinding(1, b"\x07\0\0\0")], extra={"textures": []})
    inputs = {0: b"\xff" * 8, "b": b"\1"}
    req = json.loads(json.dumps(runner._request(d, "source", d.source, inputs, 9.5, True, False)))
    # the snapshot input 0 replaces entirely is left out; the rest is the launch as recorded
    assert Dispatch.from_json(req["dispatch"]).to_json() == runner._without_replaced(d, inputs).to_json()
    assert req["dispatch"]["buffers"][0]["data"] is None
    assert {k: v for k, v in req.items() if k != "dispatch"} == {
        "kind": "source", "payload": d.source, "inputs": [[0, "//////////8="], ["b", "AQ=="]],
        "timeout_s": 9.5, "validation": True, "outputs": False}


def test_a_failed_command_buffer_with_validation_reports_on_stderr_is_a_validation_run(monkeypatch):
    """The layer's report reached stderr only and the command buffer failed: the run is a
    'validation' run (it was 'error', so stage A made no finding of it); a timeout stays one."""
    import subprocess

    from airlean.dispatch import Dispatch
    report = ("=" * 65 + "\nInvalid Metal usage: Invalid store in 'device' or 'constant' address space "
              'at offset 256, executing compute function: "k" \n' + "=" * 65 + "\n")
    for status, want in (("error", "validation"), ("ok", "validation"), ("timeout", "timeout")):
        monkeypatch.setattr(runner, "run_worker", lambda *a, s=status, **kw: (
            subprocess.CompletedProcess([], 0, "", report), {"status": s, "error": "x"}))
        r = runner.run_on_gpu(Dispatch(kernel="k", source="//"), validation=True)
        assert r.status == want and r.validation_messages[0].startswith("Invalid Metal usage"), status
