"""Tests for `airlean.targets.candle`, `airlean.fuzz.candle_backend`, and bench wiring."""
from __future__ import annotations

import json
import sys
from pathlib import Path

import numpy as np

from airlean.dev import bench
from airlean.fuzz import backends
from airlean.fuzz.candle_backend import (
    CandleBackend,
    decode_tensor,
    encode_tensor,
    make_matmul_strided_batch_case,
    make_sdpa_causal_bd128_case,
)
from airlean.targets import candle


def test_parse_cargo_test_executables():
    sample = "\n".join([
        json.dumps({"reason": "compiler-artifact", "executable": None}),
        json.dumps({"reason": "compiler-artifact", "executable": "/tmp/target/debug/deps/candle_core-abc"}),
        json.dumps({"reason": "compiler-artifact", "executable": "/tmp/target/debug/deps/candle_core-abc"}),
        json.dumps({"reason": "compiler-artifact", "executable": "/tmp/target/debug/deps/metal_tests-def"}),
        json.dumps({"reason": "build-finished", "success": True}),
    ])
    exes = candle.parse_cargo_test_executables(sample)
    assert exes == [
        Path("/tmp/target/debug/deps/candle_core-abc"),
        Path("/tmp/target/debug/deps/metal_tests-def"),
    ]


def test_candle_bench_rows_have_target_detection_paths():
    by_id = {c.id: c for c in bench.registry()}
    for bid, case_name in (
        ("B-candle3863", "kquant_mul_mv"),
        ("B-candle3852", "sdpa_causal_bd128"),
        ("B-candle4033", "matmul_strided_batch"),
    ):
        c = by_id[bid]
        assert c.path == "target"
        assert c.venv == "candle"
        assert c.params["target"] == "candle"
        assert c.params["only"] == case_name
        assert "oob-read" in c.params["kinds"]


def test_candle_fuzzer_backend_protocol_and_bridge(tmp_path: Path):
    # Registering via backends.get("candle")
    b = backends.get("candle")
    assert isinstance(b, CandleBackend)
    assert b.dt("float32") == "f32"
    assert b.dt("float16") == "f16"

    # Encode/decode roundtrip with view
    arr = np.arange(12, dtype=np.float32).reshape(3, 4)
    enc = encode_tensor(arr, "float32", "gpu", [("transpose", [1, 0])])
    assert enc["device"] == "metal"
    assert enc["dtype"] == "f32"
    dec = decode_tensor(enc)
    assert np.array_equal(dec, arr)

    # Mock JSON-over-stdio bridge executing strided-batch matmul
    bridge = tmp_path / "mock_candle_bridge.py"
    bridge.write_text(
        f"#!{sys.executable}\n"
        "import json, sys, numpy as np\n"
        "from airlean.fuzz.backends import np_view\n"
        "from airlean.fuzz.candle_backend import decode_tensor, encode_tensor\n"
        "req = json.loads(sys.stdin.readline())\n"
        "a = np_view(decode_tensor(req['inputs'][0]), req['inputs'][0]['views'])\n"
        "b = np_view(decode_tensor(req['inputs'][1]), req['inputs'][1]['views'])\n"
        "out = np.matmul(a, b).astype(np.float32)\n"
        "print(json.dumps({'output': encode_tensor(out, 'float32', 'gpu')}))\n",
        encoding="utf-8",
    )
    bridge.chmod(0o755)

    cb = CandleBackend(bridge=str(bridge))
    case = make_matmul_strided_batch_case(seed=3)
    ta = cb.view(cb.array(case["a"], "float32", "gpu"), case["views_a"], "gpu")
    tb = cb.view(cb.array(case["b"], "float32", "gpu"), case["views_b"], "gpu")
    got = cb.to_numpy(cb.eval_op("matmul", [ta, tb]))
    assert np.allclose(got, case["ref"], atol=1e-4)

    sdpa_case = make_sdpa_causal_bd128_case(seed=1)
    assert sdpa_case["ref"].shape == (1, 2, 35, 128)
    assert np.all(np.isfinite(sdpa_case["ref"]))


def test_candle_cli_list_and_usage(capsys):
    assert candle.main(["--list"]) == 0
    out = capsys.readouterr().out
    assert "kquant_mul_mv" in out and "B-candle3863" in out
    assert "sdpa_causal_bd128" in out and "B-candle3852" in out
    assert "matmul_strided_batch" in out and "B-candle4033" in out
    assert candle.main(["--no-analyze"]) == 2
