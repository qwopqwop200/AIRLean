"""Tests for Metal 4.1 packed numeric (FP8/FP4/UE8M0) and MX matmul2d probes."""
from __future__ import annotations

import json
from pathlib import Path

import pytest

from airlean.hazard.assumptions import REGISTRY

ROOT = Path(__file__).resolve().parents[2]


def test_packed_probes_registered_and_present_in_results():
    from eval.research import run_probes

    probe_keys = {p[0] for p in run_probes.PROBES}
    assert "packed.numerics" in probe_keys
    assert "packed.mx_matmul2d" in probe_keys
    assert "packed.numerics" in run_probes.FAST_DRIFT_PROBES
    assert "packed.mx_matmul2d" in run_probes.FAST_DRIFT_PROBES

    assert "PACKED_FLOAT_FORMAT" in REGISTRY
    assert "MX_MATMUL2D_SCALE" in REGISTRY

    results = json.loads((ROOT / "eval/research/results.json").read_text())
    num = results["packed.numerics"]
    assert num["e4m3fn"]["unpack_all_256_exact"] is True
    assert num["e4m3fn"]["pack_roundtrip_254_exact"] is True
    assert num["e5m2"]["unpack_all_256_exact"] is True
    assert num["e5m2"]["pack_nosat_roundtrip_exact"] is True
    assert num["fp4_e2m1"]["unpack_all_16_exact"] is True
    assert num["fp4_e2m1"]["low_nibble_is_even_lane"] is True
    assert num["ue8m0"]["normal_1_to_254_bit_exact"] is True

    mx = results["packed.mx_matmul2d"]
    assert mx["e4m3_x_e4m3_k64"]["status"] == "ok"
    assert mx["e5m2_x_e5m2_k64"]["status"] == "ok"
    assert mx["e2m1_x_e2m1_k64"]["max_ulp_vs_exact"] == 0
    assert mx["half_x_e4m3_k64"]["status"] == "ok"


@pytest.mark.gpu
@pytest.mark.toolchain
def test_packed_probes_live_no_drift():
    from airlean.air.compile import std_supported
    if not std_supported("metal4.1"):
        pytest.skip("Metal 4.1 toolchain required")
    from eval.research.probes import packed

    num = packed.numerics()
    assert num["e4m3fn"]["unpack_all_256_exact"] is True
    assert num["e5m2"]["unpack_all_256_exact"] is True
    assert num["fp4_e2m1"]["unpack_all_16_exact"] is True
    assert num["ue8m0"]["normal_1_to_254_bit_exact"] is True

    mx = packed.mx_matmul2d()
    assert mx["e2m1_x_e2m1_k64"]["max_ulp_vs_exact"] == 0
    assert mx["e4m3_x_e4m3_k64"]["deterministic"] is True
