"""Tests for N4: native `mlx-swift` target driver (`airlean.targets.mlx_swift`)."""
from __future__ import annotations

from pathlib import Path

import pytest

from airlean.targets import mlx_swift


def test_classify_mlx_swift_kernel_and_package_products(tmp_path: Path):
    assert mlx_swift.classify_mlx_swift_kernel("steel_gemm_fused_float16") == "matmul"
    assert mlx_swift.classify_mlx_swift_kernel("sdpa_vector_q4") == "fast_attn"
    assert mlx_swift.classify_mlx_swift_kernel("arg_reduce_row") == "reduce"
    assert mlx_swift.classify_mlx_swift_kernel("affine_qmm_4bit") == "matmul"
    assert mlx_swift.classify_mlx_swift_kernel("mlx_swift_custom_scale") == "elementwise"
    assert mlx_swift.classify_mlx_swift_kernel("mystery_op") == "other"

    desc = {
        "name": "mlx-swift-examples",
        "products": [
            {"name": "MLXLLM", "type": {"library": ["automatic"]}},
            {"name": "llm-tool", "type": {"executable": None}},
            {"name": "mnist-tool", "type": {"executable": None}},
        ],
    }
    assert mlx_swift.executable_products(desc) == ["llm-tool", "mnist-tool"]

    with pytest.raises(FileNotFoundError, match="Package.swift"):
        mlx_swift.describe_swift_package(tmp_path / "no_pkg")
    with pytest.raises(FileNotFoundError, match="mlx-swift binary not found"):
        mlx_swift.record_binary(tmp_path / "missing_bin", tmp_path / "out.jsonl")


@pytest.mark.gpu
def test_mlx_swift_live_swiftc_metal_buggy_and_fixed(tmp_path: Path, monkeypatch):
    """Compile real Swift `import Metal` binaries with Apple swiftc, record on M4 Pro, and verify buggy/fixed pair."""
    monkeypatch.setattr(mlx_swift, "OUT", tmp_path)

    # Clean Swift Metal compute binary -> exit 0, 0 findings
    rc_ok = mlx_swift.main(["--smoke", "--tag", "swift_ok"])
    assert rc_ok == 0
    rec_ok = tmp_path / "targets" / "swift_ok" / "mlx_swift_smoke_ok.jsonl"
    assert rec_ok.is_file()

    # Buggy OOB Swift Metal compute binary -> exit 1, definite oob-write
    bin_bug = mlx_swift.build_swift_metal_smoke(tmp_path / "bug_bin", buggy=True)
    rec_bug = tmp_path / "bug.jsonl"
    ds = mlx_swift.record_binary(bin_bug, rec_bug)
    assert len(ds) == 1
    summary = mlx_swift.analyze_recording(rec_bug, custom_only=True, gpu=True, workers=1)
    assert summary["dispatches"] == 1 and summary["custom_kernels"] == 1
    assert summary["exit_code"] == 1, summary
    assert any(f["kind"] == "oob-write" and f["tier"] == "definite" for f in summary["findings"]), summary["findings"]
