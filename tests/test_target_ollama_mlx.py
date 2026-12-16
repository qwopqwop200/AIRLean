"""Tests for `airlean.targets.ollama_mlx` (Ollama MLX runner target driver)."""
from __future__ import annotations

from pathlib import Path
from types import SimpleNamespace

from airlean.targets import ollama_mlx


def test_select_custom_kernels_filters_mlx_and_system():
    d_custom_src = SimpleNamespace(kernel="ollama_rope_custom", source="kernel void ...", library_path="")
    d_custom_lib = SimpleNamespace(kernel="ollama_quant", source="", library_path="/tmp/ollama_custom.metallib")
    d_mlx_std = SimpleNamespace(kernel="steel_gemm", source="", library_path="/opt/lib/mlx.metallib")
    d_sys = SimpleNamespace(kernel="mps_conv", source="", library_path="/System/Library/MPS.metallib")

    all_ds = [d_custom_src, d_custom_lib, d_mlx_std, d_sys]
    sel = ollama_mlx.select_custom_kernels(all_ds, all_kernels=False)
    assert [d.kernel for d in sel] == ["ollama_rope_custom", "ollama_quant"]
    assert len(ollama_mlx.select_custom_kernels(all_ds, all_kernels=True)) == 4


def test_main_usage_and_logging(monkeypatch, tmp_path: Path):
    assert ollama_mlx.main(["--no-analyze"]) == 2

    monkeypatch.setattr(ollama_mlx, "OUT", tmp_path)
    fake_bin = tmp_path / "mlxrunner"
    fake_bin.write_text("#!/bin/sh\nexit 0\n", encoding="utf-8")
    fake_bin.chmod(0o755)

    monkeypatch.setattr(
        ollama_mlx,
        "record_runner",
        lambda exe, root, **kw: {
            "run": "mlxrunner",
            "binary": str(exe),
            "dispatches": 4,
            "custom_dispatches": 2,
            "kernels": 2,
            "custom_kernels": ["ollama_custom_k"],
            "program_ok": True,
            "program": "exited with status 0",
            "secs": 0.1,
        },
    )
    monkeypatch.setattr(
        ollama_mlx,
        "analyze_recording",
        lambda root, **kw: {
            "run": "mlxrunner",
            "dispatches": 4,
            "analysed": 2,
            "kernels": 2,
            "bugs": 0,
            "stats": {"sem:analyzed": 2},
            "tiers": {},
            "not_analysed": [],
            "secs": 0.2,
        },
    )
    rc = ollama_mlx.main(["--bin", str(fake_bin), "--tag", "smoke", "--resign-copy"])
    assert rc == 0
    log = (tmp_path / "targets" / "ollama_mlx" / "smoke" / "driver.log").read_text(encoding="utf-8")
    assert '"ollama_custom_k"' in log
