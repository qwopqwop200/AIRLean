"""Contract tests for `doctor --json`, `explain --json`, and batch `kernel` API."""
from __future__ import annotations

import json
from pathlib import Path

import pytest

from airlean import cli
from airlean.checks import kernel
from airlean.dispatch import BufferBinding, Dispatch

REPO = Path(__file__).resolve().parents[2]


def test_doctor_json_matches_schema(tmp_path: Path, capsys):
    jsonschema = pytest.importorskip("jsonschema")
    schema = json.loads((REPO / "docs" / "schema" / "doctor-v1.json").read_text(encoding="utf-8"))

    out = tmp_path / "doctor.json"
    code = cli.main(["doctor", "--json", str(out)])
    assert code in (0, 4)
    doc = json.loads(out.read_text(encoding="utf-8"))
    jsonschema.validate(doc, schema)
    assert doc["exit_code"] == code
    assert doc["passed"] == (code == 0)

    # Bare `--json` writes JSON to stdout
    capsys.readouterr()
    code2 = cli.main(["doctor", "--json"])
    assert code2 == code
    doc2 = json.loads(capsys.readouterr().out)
    jsonschema.validate(doc2, schema)


@pytest.mark.toolchain
def test_explain_json_matches_schema(tmp_path: Path, capsys):
    jsonschema = pytest.importorskip("jsonschema")
    schema = json.loads((REPO / "docs" / "schema" / "explain-v1.json").read_text(encoding="utf-8"))

    src = (
        "#include <metal_stdlib>\n"
        "using namespace metal;\n"
        "kernel void oob_exp(device const float *a [[buffer(0)]],\n"
        "                    device float *b [[buffer(1)]],\n"
        "                    uint gid [[thread_position_in_grid]]) {\n"
        "    b[gid] = a[gid + 1];\n"
        "}\n"
    )
    d = Dispatch(
        seq=0,
        kernel="oob_exp",
        source=src,
        library_kind="source",
        dispatch_kind="threads",
        grid=(4, 1, 1),
        threads_per_threadgroup=(4, 1, 1),
        buffers=[
            BufferBinding(index=0, length=16, offset=0, buffer_id="0x10", alloc_length=16,
                          data=b"\x00" * 16, data_valid=True),
            BufferBinding(index=1, length=16, offset=0, buffer_id="0x20", alloc_length=16,
                          data=b"\x00" * 16, data_valid=True),
        ],
    )
    rec = tmp_path / "rec.jsonl"
    rec.write_text(d.to_json() + "\n", encoding="utf-8")

    out = tmp_path / "explain.json"
    assert cli.main(["explain", str(rec), "--seq", "0", "--json", str(out)]) == 0
    doc = json.loads(out.read_text(encoding="utf-8"))
    jsonschema.validate(doc, schema)
    assert doc["finding"]["kind"] == "oob-read"
    assert doc["hit"] is True
    assert doc["fault"] is not None and doc["fault"]["kind"] == "oob-read"
    assert len(doc["steps"]) >= 1

    # Bare `--json` writes JSON to stdout
    capsys.readouterr()
    assert cli.main(["explain", str(rec), "--seq", "0", "--json"]) == 0
    doc2 = json.loads(capsys.readouterr().out)
    jsonschema.validate(doc2, schema)


@pytest.mark.toolchain
def test_kernel_batch_api_and_cli(tmp_path: Path, capsys):
    buggy_src = (
        "#include <metal_stdlib>\nusing namespace metal;\n"
        "kernel void k_bug(device const float *a [[buffer(0)]], device float *b [[buffer(1)]],\n"
        "                  uint i [[thread_position_in_grid]]) { b[i] = a[i + 1]; }\n"
    )
    fixed_src = (
        "#include <metal_stdlib>\nusing namespace metal;\n"
        "kernel void k_ok(device const float *a [[buffer(0)]], device float *b [[buffer(1)]],\n"
        "                 uint i [[thread_position_in_grid]]) { b[i] = a[i]; }\n"
    )
    specs = [
        {"source": buggy_src, "kernel": "k_bug", "grid": [8], "threadgroup": [8],
         "buffers": ["a=8:float32:arange", "b=8:float32:0"]},
        {"source": fixed_src, "kernel": "k_ok", "grid": [8], "threadgroup": [8],
         "buffers": ["a=8:float32:arange", "b=8:float32:0"]},
        {"source": "not valid metal code {{{", "kernel": "k_err", "grid": [8], "threadgroup": [8],
         "buffers": ["a=8:float32:0"]},
    ]
    res = kernel.check_batch(specs, no_gpu=True)
    assert len(res) == 3
    assert res[0]["exit_code"] == 1 and any(f["kind"] == "oob-read" for f in res[0]["findings"])
    assert res[1]["exit_code"] == 0 and res[1]["ok"] is True
    assert res[2]["exit_code"] in (2, 4) and res[2]["compile_error"]

    # CLI --batch FILE.jsonl
    batch_file = tmp_path / "specs.jsonl"
    batch_file.write_text("\n".join(json.dumps(s) for s in specs[:2]) + "\n", encoding="utf-8")
    capsys.readouterr()
    rc = cli.main(["kernel", "--batch", str(batch_file), "--no-gpu", "--json", "-"])
    assert rc == 1
    out_doc = json.loads(capsys.readouterr().out)
    assert out_doc["schema"] == "airlean-kernel-batch"
    assert [r["exit_code"] for r in out_doc["results"]] == [1, 0]
