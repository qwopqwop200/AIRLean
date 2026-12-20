"""`airlean explain REC --seq N`: the witness thread's instructions up to the
finding, with values and source lines."""
import struct

import pytest

from airlean import cli
from airlean.dispatch import BufferBinding, Dispatch
from airlean.report.explain import fmt_value

SRC = """#include <metal_stdlib>
using namespace metal;
kernel void shift(device float* out [[buffer(0)]], const device float* in [[buffer(1)]],
                  uint i [[thread_position_in_grid]]) {
    float v = in[i + 1];
    out[i] = v * 2.0f;
}
"""


def test_values_are_short():
    assert fmt_value(0.1 + 0.2) == "0.3"
    assert fmt_value((1.0, 2.0, 3.0, 4.0, 5.0)) == "(1, 2, 3, 4, ...)"
    assert fmt_value(1 << 40) == "0x10000000000" and fmt_value(7) == "7"


def _rec(tmp_path):
    d = Dispatch(kernel="shift", library_kind="source", source=SRC, dispatch_kind="threads",
                 grid=(4, 1, 1), threads_per_threadgroup=(4, 1, 1), seq=5, pid=1,
                 buffers=[BufferBinding(0, 16, buffer_id="o", data=bytes(16), data_valid=True),
                          BufferBinding(1, 16, buffer_id="i", data=struct.pack("<4f", 1, 2, 3, 4),
                                        data_valid=True)])
    p = tmp_path / "r.jsonl"
    p.write_text(d.to_json() + "\n")
    return p


@pytest.mark.toolchain
def test_trace_ends_at_the_out_of_bounds_read(tmp_path, capsys):
    assert cli.main(["explain", str(_rec(tmp_path)), "--seq", "5", "--last", "2"]) == 0
    out = capsys.readouterr().out.splitlines()
    assert out[0].startswith("[DEFINITE] oob-read in shift") and "thread (3, 0, 0)" in out[0]
    assert out[1] == ("witness thread (3, 0, 0) of threadgroup (0, 0, 0): its last 2 "
                      "instructions before the finding")
    zext, gep, load = out[2:5]
    assert zext.startswith("  AIR line ") and "zext" in zext and "= 4  [line 5 of the recorded source]" in zext
    assert "getelementptr" in gep                         # i + 1 == 4: one past the end of `in`
    assert "load float" in load and "<- oob-read  [line 5 of the recorded source]" in load


@pytest.mark.toolchain
def test_bad_choices_are_usage_errors(tmp_path):
    rec = _rec(tmp_path)
    assert cli.main(["explain", str(rec), "--seq", "6"]) == 2
    assert cli.main(["explain", str(rec), "--seq", "5", "--finding", "9"]) == 2
    assert cli.main(["explain", str(rec)]) == 2
    assert cli.main(["explain", str(rec), "--fingerprint", "zzzz"]) == 2
    assert cli.main(["explain", str(rec), "--fingerprint", "0000000000000000"]) == 2


@pytest.mark.toolchain
def test_next_command_from_analyze_runs_explain(tmp_path, capsys):
    """Copying and executing the `next:` line from finding output works as-is."""
    import shlex
    import subprocess
    import sys

    rec = _rec(tmp_path)
    assert cli.main(["analyze", "--no-gpu", "--no-hazard", str(rec)]) == 1
    out = capsys.readouterr().out.splitlines()
    assert any("[seq 5, id " in line for line in out)
    nxt = next(line.split("next: ", 1)[1] for line in out if line.startswith("  next: "))
    assert "explain" in nxt and "--fingerprint" in nxt
    # Execute the exact copied `next:` command as a subprocess
    r = subprocess.run(shlex.split(nxt), capture_output=True, text=True, check=False, timeout=120)
    assert r.returncode == 0, r.stderr
    assert r.stdout.splitlines()[0].startswith("[DEFINITE] oob-read in shift")
    assert "<- oob-read" in r.stdout
    # Also works with a short unique hex prefix and for export --fingerprint
    fp = shlex.split(nxt)[-1]
    assert cli.main(["explain", str(rec), "--fingerprint", fp[:8], "--last", "1"]) == 0
    assert "<- oob-read" in capsys.readouterr().out
    assert cli.main(["export", str(rec)]) == 2
    assert cli.main(["export", str(rec), "--seq", "5", "--fingerprint", fp]) == 2
    assert cli.main(["export", str(rec), "--fingerprint", "0000000000000000"]) == 2
    assert sys.executable in nxt or "airlean" in nxt


@pytest.mark.toolchain
def test_patch_guards_the_read(tmp_path, capsys):
    """--patch (airlean/report/patch.py): a bounds guard on `in`, checked again, shown after the trace;
    the exit status stays 0 (explain never changes a verdict)."""
    assert cli.main(["explain", str(_rec(tmp_path)), "--seq", "5", "--last", "1", "--patch"]) == 0
    out = capsys.readouterr().out.splitlines()
    k = out.index("advisory patch (advice only: the finding and the exit status stay as they are):")
    assert out[k + 1].startswith("  guard AIR line ") and "is not below 4, the element count of in " \
        "[[buffer(1)]] in this launch  [line 5 of the recorded source]" in out[k + 1]
    assert out[k + 2].startswith("    - ") and "load float" in out[k + 2]
    assert "nothing new is reported" in out[-2] and out[-1].startswith("AIR: ")
