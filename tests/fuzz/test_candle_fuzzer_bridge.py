"""I3: Complete CandleBackend differential fuzzer ops and persistent Rust Metal stdio bridge."""
from __future__ import annotations

import os
import stat
import sys
from pathlib import Path

import numpy as np
import pytest

from airlean import cli
from airlean.fuzz import backends, core, ops
from airlean.fuzz import gen as G
from airlean.fuzz.candle_backend import (
    CandleBackend,
    decode_tensor,
    default_bridge_path,
    encode_tensor,
)


def test_candle_op_catalog_registered_and_generates_valid_cases():
    reg = ops.registry()
    candle_ops = {name: spec for (lib, name), spec in reg.items() if lib == "candle"}
    expected = {
        "neg", "abs", "exp", "log", "sqrt", "sqr", "sin", "cos", "tanh", "erf",
        "gelu", "silu", "relu", "recip",
        "add", "sub", "mul", "div", "maximum", "minimum",
        "sum", "mean", "softmax", "log_softmax", "argmax", "argmin",
        "matmul", "matmul_strided_batch", "sdpa", "sdpa_causal_bd128",
        "layer_norm", "rms_norm", "index_select", "gather", "cat",
    }
    assert expected <= set(candle_ops)
    for idx, name in enumerate(sorted(expected)):
        spec = candle_ops[name]
        case = spec.gen(G.Ctx(np.random.default_rng(idx), "candle"))
        variants = core.compute_refs(spec, case)
        assert variants and variants[0][1], name


def test_bfloat16_wire_roundtrip():
    arr = np.array([-3.5, -0.0, 0.0, 1.0, 1.5, 42.0], dtype=np.float32)
    enc = encode_tensor(arr, "bfloat16", "gpu")
    assert enc["dtype"] == "bf16"
    dec = decode_tensor(enc)
    assert dec.dtype == np.float32 and np.allclose(dec, arr, rtol=1e-2, atol=0)


def test_persistent_stdio_bridge_reuses_single_process(tmp_path: Path):
    """Persistent mode serves multiple eval_op calls from one child PID without respawning."""
    pid_log = tmp_path / "pids.txt"
    bridge = tmp_path / "persistent_bridge.py"
    bridge.write_text(
        f"#!{sys.executable}\n"
        "import json, os, sys\n"
        "from airlean.fuzz.candle_backend import decode_tensor, encode_tensor\n"
        f"with open({str(pid_log)!r}, 'a') as pf: pf.write(str(os.getpid()) + '\\n')\n"
        "for line in sys.stdin:\n"
        "    line = line.strip()\n"
        "    if not line: continue\n"
        "    req = json.loads(line)\n"
        "    a = decode_tensor(req['inputs'][0])\n"
        "    b = decode_tensor(req['inputs'][1]) if len(req['inputs']) > 1 else None\n"
        "    out = (a + b) if req['op'] == 'add' else (-a)\n"
        "    print(json.dumps({'output': encode_tensor(out, 'float32', 'gpu')}), flush=True)\n",
        encoding="utf-8",
    )
    bridge.chmod(bridge.stat().st_mode | stat.S_IXUSR)

    backend = CandleBackend(bridge=str(bridge), persistent=True)
    try:
        x = backend.array(np.array([1.0, 2.0, 3.0], np.float32), "float32", "gpu")
        y = backend.array(np.array([4.0, 5.0, 6.0], np.float32), "float32", "gpu")
        r1 = backend.to_numpy(backend.eval_op("add", [x, y]))
        r2 = backend.to_numpy(backend.eval_op("neg", [x]))
        r3 = backend.to_numpy(backend.eval_op("add", [y, y]))
        assert np.allclose(r1, [5.0, 7.0, 9.0])
        assert np.allclose(r2, [-1.0, -2.0, -3.0])
        assert np.allclose(r3, [8.0, 10.0, 12.0])
    finally:
        backend.close()
    pids = [ln for ln in pid_log.read_text().splitlines() if ln.strip()]
    assert len(pids) == 1, f"expected single persistent bridge PID, saw {pids}"


@pytest.mark.gpu
def test_candle_metal_bridge_live_differential_eval_and_cli(tmp_path: Path, monkeypatch):
    exe = Path(os.environ.get("AIRLEAN_CANDLE_BRIDGE") or default_bridge_path())
    if not exe.is_file():
        pytest.skip(f"candle bridge not built at {exe}")
    monkeypatch.setenv("AIRLEAN_CANDLE_BRIDGE", str(exe))
    # Reset cached backend singleton so it picks up the built bridge
    backends._B.pop("candle", None)

    reg = ops.registry()
    for name in ("neg", "exp", "add", "sum", "softmax", "matmul",
                 "sdpa", "layer_norm", "rms_norm", "index_select", "gather", "cat"):
        spec = reg[("candle", name)]
        case = spec.gen(G.Ctx(np.random.default_rng(7), "candle"))
        res = core.evaluate(spec, case, "gpu")
        assert res.error is None, (name, res.error)
        assert res.mismatches == [], (name, res.mismatches)

    # Known public candle 0.8.4 Metal bug B-candle4033: CPU rejects non-flattenable strided batch
    # (or passes if fixed), while candle 0.8.4 Metal silently runs and produces wrong output
    ms_spec = reg[("candle", "matmul_strided_batch")]
    ms_case = ms_spec.gen(G.Ctx(np.random.default_rng(7), "candle"))
    cpu_res = core.evaluate(ms_spec, ms_case, "cpu")
    gpu_res = core.evaluate(ms_spec, ms_case, "gpu")
    assert cpu_res.mismatches == []
    assert gpu_res.error is None and (len(gpu_res.mismatches) >= 1 or cpu_res.error is None)

    # End-to-end `airlean fuzz --lib candle` CLI run on Metal GPU
    out_dir = tmp_path / "candle_fuzz"
    rc = cli.main([
        "dev", "fuzz", "--lib", "candle", "--ops", "neg,add,matmul,softmax",
        "--budget-minutes", "0.12", "--seed", "0", "--out", str(out_dir),
    ])
    assert rc == 0
    assert (out_dir / "summary_candle.md").is_file()
