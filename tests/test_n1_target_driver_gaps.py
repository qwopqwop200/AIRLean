"""Tests for N1: closing target driver gaps in executorch, openmm, tinygrad, and ggml."""
from __future__ import annotations

import json
import struct
from pathlib import Path

import numpy as np
import pytest

from airlean.dispatch import BufferBinding, Dispatch
from airlean.targets import driver, executorch, ggml, openmm, tinygrad


def _write_synthetic_rec(rec_path: Path, *, buggy: bool = False) -> None:
    src = (
        "#include <metal_stdlib>\nusing namespace metal;\n"
        "kernel void k_test(device const float* x [[buffer(0)]], "
        "device float* y [[buffer(1)]], uint gid [[thread_position_in_grid]]) {\n"
        f"    y[{'gid + 1' if buggy else 'gid'}] = x[gid] + 1.0f;\n"
        "}\n"
    )
    in_bytes = struct.pack("<16f", *[float(i) for i in range(16)])
    bufs = [
        BufferBinding(0, len(in_bytes), buffer_id="0x1", alloc_length=len(in_bytes), data=in_bytes, data_valid=True),
        BufferBinding(1, len(in_bytes), buffer_id="0x2", alloc_length=len(in_bytes), data=bytes(len(in_bytes)), data_valid=True),
    ]
    rec_path.parent.mkdir(parents=True, exist_ok=True)
    rec_path.write_text(
        Dispatch(
            kernel="k_test",
            seq=0,
            pid=1,
            library_kind="source",
            source=src,
            dispatch_kind="threads",
            grid=(16, 1, 1),
            threads_per_threadgroup=(16, 1, 1),
            buffers=bufs,
        ).to_json()
        + "\n",
        encoding="utf-8",
    )


def test_executorch_inductor_ops_mode_and_empty_recording(monkeypatch, tmp_path: Path):
    monkeypatch.setattr(executorch, "OUT", tmp_path)
    calls: list[tuple] = []

    def fake_record(mod, py, root, i, n, only, snap, timeout, func_only):
        calls.append(("record", mod, i, n, only, func_only))
        return {"chunk": i, "dispatches": 3, "program_ok": True}

    def fake_analyze(root, i, all_k, workers, repeats, tl):
        calls.append(("analyze", i, all_k))
        return {"chunk": i, "dispatches": 3, "analysed": 2, "tiers": {}}

    monkeypatch.setattr(driver, "record_chunk", fake_record)
    monkeypatch.setattr(driver, "analyze_chunk", fake_analyze)

    rc = executorch.main([
        "--inductor-ops", "--tag", "ind_smoke", "--chunks", "2", "--only", "op=relu",
    ])
    assert rc == 0
    assert any(c[0] == "record" and c[1] == "airlean.targets.inductor" and c[4] == "op=relu" for c in calls)
    assert any(c[0] == "analyze" for c in calls)
    assert (tmp_path / "targets" / "executorch" / "ind_smoke" / "summary.json").is_file()

    # Empty recording returns structured zero summary without crashing
    empty_root = tmp_path / "empty_et"
    (empty_root / "rec").mkdir(parents=True)
    (empty_root / "rec" / "run_metal_test.jsonl").write_text("", encoding="utf-8")
    res = executorch.analyze_recording(empty_root, gpu=False)
    assert res["dispatches"] == 0 and res["bugs"] == 0 and res["coverage"] == {}


@pytest.mark.toolchain
def test_executorch_and_ggml_analyze_coverage_and_summary(tmp_path: Path):
    for name, fn in (
        ("et", lambda r: executorch.analyze_recording(r, name="sample", workers=1, gpu=False)),
        ("ggml", lambda r: ggml.analyze(r, "sample", workers=1, sem_time_limit=30.0, max_per_kernel=0, gpu=False)),
    ):
        root = tmp_path / name
        _write_synthetic_rec(root / "rec" / "sample.jsonl", buggy=True)
        res = fn(root)
        assert res["bugs"] >= 1, res
        assert isinstance(res["coverage"], dict) and res["coverage"], res
        assert isinstance(res["tiers"], dict)
        summary_file = root / "findings" / "sample.summary.json"
        assert summary_file.is_file()
        loaded = json.loads(summary_file.read_text(encoding="utf-8"))
        assert loaded["bugs"] >= 1 and "coverage" in loaded


def test_openmm_cli_modes_and_error_handling(monkeypatch, tmp_path: Path, capsys):
    monkeypatch.setattr(openmm, "OUT", tmp_path)
    assert "langevin_steps" in openmm.WORKLOADS

    # --list prints built-in workloads including langevin_steps
    assert openmm.main(["--list"]) == 0
    out = capsys.readouterr().out
    assert "langevin_steps" in out and "lennard_jones" in out

    # Missing recording returns structured error dict instead of raising FileNotFoundError
    err = openmm.analyze_recording(tmp_path / "missing_root", name="nope", gpu=False)
    assert err["error"] == "no recording" and err["bugs"] == 0

    # --no-record with no recordings returns exit code 4 (tool failure)
    assert openmm.main(["--tag", "empty_omm", "--no-record", "--no-gpu"]) == 4

    # Recording error on one workload is caught and surfaced via exit code 4
    monkeypatch.setattr(
        openmm,
        "record_workload",
        lambda w, root, **kw: (_ for _ in ()).throw(RuntimeError("openmm missing")),
    )
    rc = openmm.main(["--tag", "err_omm", "--workloads", "langevin_steps", "--no-analyze"])
    assert rc == 4


def test_tinygrad_expanded_cases_and_references():
    cs = dict(tinygrad.cases())
    assert "dtype=bfloat16/kind=assign/op=assign_shift" in cs
    assert "dtype=float32/kind=matmul/op=matmul" in cs
    assert "dtype=bfloat16/kind=matmul/op=matmul" in cs
    assert "dtype=float16/kind=conv2d/op=conv2d" in cs
    assert "dtype=int32/kind=int/op=floordiv" in cs
    assert "dtype=uint8/kind=int/op=lt" in cs
    assert "dtype=float32/kind=cast/op=f32_to_bf16" in cs

    # Pure-NumPy reference helpers
    x = np.array([10, 7, 4], dtype=np.int32)
    y = np.array([3, 7, 5], dtype=np.int32)
    assert np.array_equal(tinygrad._ref_int("floordiv", x, y), [3.0, 1.0, 0.0])
    assert np.array_equal(tinygrad._ref_int("mod", x, y), [1.0, 0.0, 4.0])
    assert np.array_equal(tinygrad._ref_int("lt", x, y), [0.0, 0.0, 1.0])
    assert np.array_equal(tinygrad._ref_int("eq", x, y), [0.0, 1.0, 0.0])

    inp = np.ones((1, 2, 4, 4), dtype=np.float32)
    wt = np.ones((3, 2, 3, 3), dtype=np.float32)
    conv = tinygrad._ref_conv2d(inp, wt)
    assert conv.shape == (1, 3, 2, 2)
    assert np.allclose(conv, 18.0)


def test_ggml_extended_quant_tbo_and_cli_flags(monkeypatch, tmp_path: Path, capsys):
    monkeypatch.setattr(ggml, "OUT", tmp_path)
    assert {"s15m_q4_k", "s15m_q5_k", "s15m_q6_k", "s15m_f16", "s15m_bf16"} <= set(ggml.QUANT_RUNS)
    assert {"tbo_mul_mat_kquant", "tbo_mul_mat_iq", "tbo_flash_attn_quant", "tbo_diag_mask"} <= set(ggml.TBO_RUNS)

    # --list enumerates all run groups
    assert ggml.main(["--list"]) == 0
    listed = capsys.readouterr().out.splitlines()
    assert "s15m_q4_k" in listed and "tbo_mul_mat_kquant" in listed

    # Custom --model builds expected llama-completion argv
    argv = ggml._cmd(Path("/bin_dir"), Path("/models"), "custom_foo", custom_model=Path("/tmp/foo.gguf"))
    assert argv[0] == "/bin_dir/llama-completion" and argv[2] == "/tmp/foo.gguf"

    # Missing binary fails cleanly with exit code 4 and logs error
    rc = ggml.main(["--tag", "missing_bin", "--bin", str(tmp_path / "nobin"), "--runs", "s15m_q4_k", "--no-analyze"])
    assert rc == 4
    log_txt = (tmp_path / "targets" / "llamacpp" / "missing_bin" / "driver.log").read_text(encoding="utf-8")
    assert "ggml executable not found" in log_txt
