"""Golden v0.1 recordings: recordings of format 1.2 made by the
v0.1 recorder from the MLX programs in examples/ (MLX 0.32.4, Apple M4 Pro), with machine paths
rewritten to /corpus/. The current reader must read them, and `analyze --no-gpu` must give the
same findings and exit status and write a --json document that docs/schema/findings-v1.json
accepts. A change that breaks this breaks recordings users already have."""
import gzip
import json
import warnings
from pathlib import Path

import pytest
from test_findings_json import SCHEMA, errors

from airlean import cli
from airlean.errors import FINDINGS, OK
from airlean.record.reader import RecordingWarning, read_dispatches
from airlean.record.recorder import load_meta

GOLDEN = Path(__file__).parents[1] / "fixtures" / "golden-v0.1"
OOB = ("definite", "oob-read", "custom_kernel_diff_float_float")
RACE = ("definite", "race", "custom_kernel_reverse64_float_float")
# program: (custom kernel, findings as (tier, kind, kernel), exit status)
EXPECTED = {
    "mlx_oob": ("custom_kernel_diff_float_float", [OOB], FINDINGS),
    "mlx_oob_fixed": ("custom_kernel_diff_float_float", [], OK),
    "mlx_race": ("custom_kernel_reverse64_float_float", [RACE, RACE], FINDINGS),
    "mlx_race_fixed": ("custom_kernel_reverse64_float_float", [], OK),
}


def unpack(tmp_path, name: str) -> Path:
    for f in (GOLDEN / name).iterdir():
        data = f.read_bytes()
        (tmp_path / f.name.removesuffix(".gz")).write_bytes(gzip.decompress(data) if f.suffix == ".gz" else data)
    return tmp_path / "r.jsonl"


@pytest.mark.parametrize("name", EXPECTED)
def test_golden_recording_is_read(tmp_path, name, capsys):
    rec = unpack(tmp_path, name)
    assert [m["format_version"] for m in load_meta(rec) if m["phase"] == "start"] == ["1.2"]
    with warnings.catch_warnings():
        warnings.simplefilter("ignore", RecordingWarning)      # /corpus/.../mlx.metallib is gone
        ds = read_dispatches(rec)
    kernel = EXPECTED[name][0]
    assert [(d.seq, d.kernel, d.library_kind) for d in ds] == [(0, "arangefloat32", "metallib"),
                                                               (1, kernel, "source")]
    assert all(b.data is not None for d in ds for b in d.buffers)       # every binding has its snapshot
    out = tmp_path / "f.json"          # a real --json document (no toolchain needed without stage B)
    with warnings.catch_warnings():
        warnings.simplefilter("ignore", RecordingWarning)
        cli.main(["analyze", str(rec), "--no-gpu", "--no-sem", "--json", str(out)])
    assert errors(json.loads(out.read_text()), SCHEMA) == []


@pytest.mark.toolchain     # the custom kernels are compiled from their recorded source
@pytest.mark.parametrize("name", EXPECTED)
def test_golden_recording_gives_its_findings(tmp_path, name, capsys):
    rec = unpack(tmp_path, name)
    out = tmp_path / "f.json"
    with warnings.catch_warnings():
        warnings.simplefilter("ignore", RecordingWarning)
        code = cli.main(["analyze", str(rec), "--no-gpu", "--json", str(out)])
    doc = json.loads(out.read_text())
    assert (code, doc["exit_code"]) == (EXPECTED[name][2],) * 2
    assert sorted((f["tier"], f["kind"], f["kernel"]) for f in doc["findings"]) == EXPECTED[name][1]
    assert errors(doc, SCHEMA) == []
