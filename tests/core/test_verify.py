"""Witness certificates and `airlean verify` (airlean/engine/verify.py), GPU-free; the certificate's
contents through the former Python re-check (tests/verify_ref.py)."""
import copy
import json
import struct
from pathlib import Path

import pytest
from verify_ref import verify

from airlean import cli
from airlean.analyze import analyze_dispatches
from airlean.dispatch import DEFINITE, BufferBinding, Dispatch, load_jsonl
from airlean.engine.verify import REFUTED, UNCHECKED, VERIFIED

pytestmark = pytest.mark.toolchain

SRC = r"""
#include <metal_stdlib>
using namespace metal;
kernel void diff(device const float* a [[buffer(0)]], device float* o [[buffer(1)]],
                 uint i [[thread_position_in_grid]]) { o[i] = a[i + 1] - a[i]; }
"""


@pytest.fixture(scope="module")
def run(tmp_path_factory):
    """A recording of one launch whose last thread reads one float past `a`, and the analysis's
    certificate of that DEFINITE oob-read."""
    rec = tmp_path_factory.mktemp("verify") / "r.jsonl"
    a = struct.pack("<64f", *range(64))
    d = Dispatch(kernel="diff", library_kind="source", source=SRC, dispatch_kind="threads",
                 grid=(64, 1, 1), threads_per_threadgroup=(32, 1, 1), pid=1, seq=0,
                 buffers=[BufferBinding(0, 256, buffer_id="0xa", alloc_length=256, data=a, data_valid=True),
                          BufferBinding(1, 256, buffer_id="0xb", alloc_length=256, data=bytes(256),
                                        data_valid=True)])
    rec.write_text(d.to_json() + "\n")
    out = analyze_dispatches(load_jsonl(str(rec)), gpu=False, workers=1, rec=str(rec), witness=True)
    (f, cert), = out.certificates
    assert f.tier == DEFINITE and f.kind == "oob-read"
    return rec, cert


def test_certificate_names_launch_inputs_and_fact(run):
    _rec, cert = run
    assert cert["dispatch"]["kernel"] == "diff" and cert["dispatch"]["grid"] == [64, 1, 1]
    assert [x["from"] for x in cert["inputs"]] == ["snapshot", "snapshot"]
    assert cert["finding"]["thread"] == [[1, 0, 0], [31, 0, 0]]
    assert cert["finding"]["fact"]["offset"] == 256 and cert["finding"]["fact"]["size"] == 256
    assert cert["air_sha256"]


def test_verified(run):
    assert verify(run[1])[0] == VERIFIED


def _tampered(cert, path, value):
    c = copy.deepcopy(cert)
    *keys, last = path
    x = c
    for k in keys:
        x = x[k]
    x[last] = value
    return c


@pytest.mark.parametrize("path,value,verdict", [
    (("finding", "thread"), [[0, 0, 0], [31, 0, 0]], REFUTED),   # that thread reads a[32]: in bounds
    (("finding", "thread"), [[2, 0, 0], [0, 0, 0]], REFUTED),    # not a thread of the launch
    (("finding", "fact", "offset"), 252, REFUTED),               # inside the buffer
    (("finding", "fact", "size"), 4096, REFUTED),                # not a size of buffer(0)
    (("inputs", 0, "sha256"), "0" * 64, UNCHECKED),              # other input bytes
    (("air_sha256",), "0" * 64, UNCHECKED),                      # other AIR
    (("dispatch", "grid"), [128, 1, 1], UNCHECKED),              # another launch
    (("recording",), "/nonexistent.jsonl", UNCHECKED),
])
def test_tampered(run, path, value, verdict):
    assert verify(_tampered(run[1], path, value))[0] == verdict


def test_launch_source_does_not_skip_the_rerun(run):
    """Only a launch-limit finding is verified from the grid alone: another kind that claims
    the launch check as its source still needs the interpreter to show it."""
    c = _tampered(_tampered(run[1], ("finding", "source"), "launch"),
                  ("finding", "thread"), [[0, 0, 0], [31, 0, 0]])   # in bounds
    assert verify(c)[0] == REFUTED


@pytest.mark.parametrize("path,value", [
    (("dispatch",), {"pid": 1}),                                  # no epoch / seq
    (("finding", "fact", "alloc"), "buffer(x"),                   # not a binding
    (("inputs",), None),
])
def test_malformed_certificate_cannot_be_checked(run, path, value):
    assert verify(_tampered(run[1], path, value))[0] == UNCHECKED


def test_certificate_v2_names_the_line_air_bytes_and_witness(run):
    """Version 2: what the Lean checker reads from the recording itself."""
    from airlean.engine.verify import _sha, dispatch_lines
    rec, cert = run
    assert cert["schema_version"] == 2
    line = cert["dispatch"]["line"]
    assert dispatch_lines(rec, {(1, 0, 0)}) == {(1, 0, 0): line}
    with open(rec, "rb") as f:
        f.seek(line["offset"])
        assert _sha(f.readline().rstrip(b"\n")) == line["sha256"]
    assert cert["dispatch"]["source_sha256"] == _sha(SRC.encode()) and cert["dispatch"]["library_path"] is None
    assert _sha(Path(cert["air_path"]).read_bytes()) == cert["air_sha256"]
    assert [(x["bytes"], x["before_bytes"]) for x in cert["inputs"]] == [(256, None), (256, None)]
    assert cert["witness"] == {"threadgroups": [[1, 0, 0]], "fill": ["zero", "ones", "max"]}
    assert cert["schedule"] == {"barrier_phase_order": None, "simd_lane_order": None}
    assert cert["finding"]["tier"] == DEFINITE


def test_version_1_is_still_read(run):
    c = copy.deepcopy(run[1])
    c["schema_version"] = 1
    for k in ("air_path", "witness", "schedule"):
        del c[k]
    assert verify(c)[0] == VERIFIED


def test_without_the_lean_checker_verify_stops(run, tmp_path, capsys, monkeypatch):
    """No Python re-check stands in for Lean's: without airlean-check, exit 4."""
    from airlean.lean import exe as leanexe
    monkeypatch.setattr(leanexe, "BIN", tmp_path)
    good = tmp_path / "good.json"
    good.write_text(json.dumps(run[1]))
    assert cli.main(["verify", str(good)]) == 4
    assert "the witness replay needs `lake exe airlean-check`: no airlean-check (run `airlean setup --lean`)" in capsys.readouterr().err


def test_command_exit_codes(run, tmp_path, capsys):
    good, bad = tmp_path / "good.json", tmp_path / "bad.json"
    good.write_text(json.dumps(run[1]))
    bad.write_text(json.dumps(_tampered(run[1], ("finding", "fact", "offset"), 252)))
    assert cli.main(["verify", str(good)]) == 0
    assert "verified" in capsys.readouterr().out
    assert cli.main(["verify", str(good), str(bad)]) == 1
    assert cli.main(["verify", str(tmp_path / "none.json")]) == 2
    for other in ([], {"schema": "airlean-findings"}):          # not a certificate: a usage error
        bad.write_text(json.dumps(other))
        assert cli.main(["verify", str(bad)]) == 2
