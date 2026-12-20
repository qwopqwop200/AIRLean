"""End-to-end CLI wiring tests for the 7 previously unwired engines:
1. fuzz/shapes.py -> `airlean dev fuzz --directed-shapes`
2. fuzz/model_mutate.py -> `airlean fuzz-model`
3. air/matrix.py -> `airlean kernel --msl-matrix`
4. fuzz/conformance.py -> `airlean selftest --conformance`
5. noninterference.py:check_recorded_op -> `airlean fuzz --oracle layout-mismatch`
6. fuzz/fused_optim.py -> `airlean fuzz --oracle fused-optim`
7. fuzz/random_ops.py -> `airlean fuzz --oracle random-ops`
"""
from __future__ import annotations

import json
import sys

import pytest

from airlean import cli
from airlean.dispatch import BufferBinding, Dispatch

SRC = """#include <metal_stdlib>
using namespace metal;
kernel void tile_k(device float* out [[buffer(0)]], constant uint& n [[buffer(1)]],
                   uint i [[thread_position_in_grid]]) {
    if (i < n && (i % 64) < 32) out[i] = float(i);
}
"""


@pytest.mark.toolchain
def test_1_directed_shapes_cli(tmp_path):
    rec = tmp_path / "rec.jsonl"
    d = Dispatch(
        kernel="tile_k", library_kind="source", source=SRC,
        grid=(64, 1, 1), threads_per_threadgroup=(32, 1, 1), seq=0, pid=1,
        buffers=[BufferBinding(0, 256, data=bytes(256), data_valid=True)],
    )
    rec.write_text(d.to_json() + "\n")
    out_dir = tmp_path / "out"
    rc = cli.main(["dev", "fuzz", "--directed-shapes", str(rec), "--out", str(out_dir)])
    assert rc == 0
    summary = json.loads((out_dir / "directed_shapes_directed_shapes.json").read_text())
    assert len(summary["proposals"]) >= 1


def test_2_fuzz_model_cli(tmp_path, capsys):
    out_dir = tmp_path / "models"
    rc = cli.main(["dev", "fuzz-model", "--format", "both", "--out", str(out_dir), "--json"])
    assert rc == 0
    payload = json.loads(capsys.readouterr().out)
    fmts = {c["format"] for c in payload["cases"]}
    assert fmts == {"safetensors", "gguf"}
    assert payload["findings"] == 0


@pytest.mark.toolchain
def test_3_kernel_msl_matrix_cli(tmp_path, capsys):
    metal = tmp_path / "k.metal"
    metal.write_text(SRC)
    rc = cli.main([
        "kernel", str(metal), "--msl-matrix", "--matrix-stds", "metal3.1",
        "--matrix-lean-parse", "--json", "-",
    ])
    assert rc == 0
    doc = json.loads(capsys.readouterr().out)
    assert doc["passed"] >= 1 and doc["failed"] == 0


@pytest.mark.toolchain
def test_4_selftest_conformance_cli(capsys):
    rc = cli.main(["selftest", "--conformance", "--no-gpu"])
    out = capsys.readouterr().out
    assert rc == 0
    assert "conformance:" in out and "passed" in out


@pytest.mark.gpu
def test_5_layout_mismatch_cli(tmp_path):
    pytest.importorskip("mlx")
    out_dir = tmp_path / "layout"
    rc = cli.main(["dev", "fuzz", "--lib", "mlx", "--oracle", "layout-mismatch",
                   "--ops", "neg,abs", "--out", str(out_dir)])
    assert rc == 0
    summary = json.loads((out_dir / "layout_mismatch_mlx_layout_mismatch.json").read_text())
    assert {c["op"] for c in summary["checked"]} == {"neg", "abs"}


@pytest.mark.gpu
def test_6_fused_optim_cli(tmp_path):
    pytest.importorskip("torch")
    out_dir = tmp_path / "optim"
    rc = cli.main(["dev", "fuzz", "--lib", "torch", "--oracle", "fused-optim",
                   "--ops", "sgd", "--out", str(out_dir)])
    assert rc == 0
    summary = json.loads((out_dir / "fused_optim_torch_fused_optim.json").read_text())
    assert len(summary["results"]) >= 1 and all(r["ok"] for r in summary["results"])


@pytest.mark.gpu
def test_7_random_ops_cli(tmp_path):
    pytest.importorskip("mlx")
    out_dir = tmp_path / "rand"
    rc = cli.main(["dev", "fuzz", "--lib", "mlx", "--oracle", "random-ops", "--out", str(out_dir)])
    assert rc == 0
    summary = json.loads((out_dir / "random_ops_mlx_random_ops.json").read_text())
    assert summary["checks"] >= 1 and summary["violations"] == []


def test_gpu_gate_accepts_conformance_flag():
    import subprocess
    r = subprocess.run([sys.executable, "scripts/gpu_gate.py", "--help"], capture_output=True, text=True, timeout=120)
    assert r.returncode == 0 and "--conformance" in r.stdout
