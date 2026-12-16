"""Tests for `airlean.targets.sdcpp` (stable-diffusion.cpp / ggml diffusion target)."""
from __future__ import annotations

import json
import struct
from pathlib import Path

from airlean.targets import sdcpp


def test_sd_ops_runs_cover_conv_group_norm_upscale():
    all_ops = ",".join(ops for ops, _ in sdcpp.SD_OPS_RUNS.values()).split(",")
    assert "CONV_2D" in all_ops
    assert "GROUP_NORM" in all_ops
    assert "UPSCALE" in all_ops
    assert "IM2COL" in all_ops


def test_write_tiny_safetensors_valid_format(tmp_path: Path):
    p = sdcpp.write_tiny_safetensors(tmp_path / "tiny.safetensors", seed=7)
    raw = p.read_bytes()
    header_len = struct.unpack("<Q", raw[:8])[0]
    header = json.loads(raw[8:8 + header_len].decode("utf-8"))
    assert len(header) >= 6
    data_len = len(raw) - 8 - header_len
    for meta in header.values():
        assert meta["dtype"] == "F32"
        start, end = meta["data_offsets"]
        n = 1
        for d in meta["shape"]:
            n *= d
        assert end - start == n * 4
        assert end <= data_len


def test_argv_builders(tmp_path: Path):
    ops_cmd = sdcpp.ops_argv(tmp_path, "sd_group_norm")
    assert ops_cmd[:5] == [str(tmp_path / "test-backend-ops"), "test", "-b", "MTL0", "-o"]
    assert ops_cmd[5] == "GROUP_NORM"

    sd_cmd = sdcpp.sd_cli_argv(tmp_path / "sd-cli", tmp_path / "m.safetensors", tmp_path / "o.png")
    assert sd_cmd[0] == str(tmp_path / "sd-cli")
    assert "-m" in sd_cmd and "--steps" in sd_cmd


def test_main_unknown_run_exits_2():
    assert sdcpp.main(["--runs", "no_such_run", "--no-record", "--no-analyze"]) == 2


def test_main_logging_and_exit_status(monkeypatch, tmp_path: Path):
    monkeypatch.setattr(sdcpp, "OUT", tmp_path)
    monkeypatch.setattr(
        sdcpp,
        "run_ops",
        lambda bin_dir, name, root, smax, to: {
            "run": name,
            "dispatches": 3,
            "kernels": 1,
            "kernel_names": [f"kernel_{name}"],
            "program_ok": True,
            "program": "exited with status 0",
            "tbo_failures": 0,
            "secs": 0.1,
        },
    )
    monkeypatch.setattr(
        sdcpp.ggml,
        "analyze",
        lambda root, name, workers, tl, mpk: {
            "run": name,
            "dispatches": 3,
            "analysed": 1,
            "kernels": 1,
            "bugs": 0,
            "stats": {"sem:analyzed": 1},
            "tiers": {},
            "not_analysed": [],
            "secs": 0.1,
        },
    )
    rc = sdcpp.main(["--tag", "t", "--runs", "sd_group_norm,sd_upscale"])
    assert rc == 0
    log = (tmp_path / "targets" / "sdcpp" / "t" / "driver.log").read_text(encoding="utf-8")
    assert '"sd_group_norm"' in log and '"sd_upscale"' in log
