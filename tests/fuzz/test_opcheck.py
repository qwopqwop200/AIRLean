"""Unit and integration tests for op-level CPU cross-check."""
from __future__ import annotations

import json
import zipfile
from pathlib import Path

import numpy as np
import pytest

from airlean import analyze
from airlean.dispatch import BufferBinding, Dispatch
from airlean.gpu import opcheck
from airlean.lean import seal


def _write_bundle(path: Path, op: str, args_tensors: dict[str, np.ndarray], gpu_out: np.ndarray,
                  cpu_out: np.ndarray, *, extra_args=(), kwargs=None, where=(0,), kind="value",
                  reps=3, python_exe="/usr/bin/python3") -> Path:
    def pack(zf, key: str, arr: np.ndarray) -> dict:
        c = np.ascontiguousarray(arr)
        zf.writestr(f"{key}.bin", c.tobytes())
        return {
            "__tensor__": key,
            "dtype": c.dtype.name,
            "shape": list(c.shape),
            "strides": [s // c.itemsize for s in c.strides],
            "offset": 0,
        }

    with zipfile.ZipFile(path, "w") as zf:
        arg_list = [pack(zf, k, v) for k, v in args_tensors.items()] + list(extra_args)
        meta = {
            "op": op,
            "args": arg_list,
            "kwargs": kwargs or {},
            "out_idx": 0,
            "kind": kind,
            "where": list(where),
            "gpu_out": pack(zf, "gpu_out", gpu_out),
            "cpu_out": pack(zf, "cpu_out", cpu_out),
            "reps": reps,
            "python": python_exe,
        }
        zf.writestr("meta.json", json.dumps(meta))
    return path


def _write_rec_with_opdiff(tmp_path: Path, opdiff: dict, kernel: str = "k_test") -> tuple[Path, list[Dispatch]]:
    rec = tmp_path / "rec.jsonl"
    rec.write_text("")
    (tmp_path / "rec.jsonl.meta.jsonl").write_text(
        json.dumps({"phase": "mark", "label": "airlean:opdiff " + json.dumps(opdiff)}) + "\n"
    )
    d = Dispatch(
        kernel=kernel,
        grid=(1, 1, 1),
        threads_per_threadgroup=(1, 1, 1),
        buffers=[BufferBinding(index=0, length=4, data=b"\x00" * 4, data_valid=True)],
        seq=opdiff.get("lo", 0),
    )
    return rec, [d]


def test_opcheck_promotes_via_lean_fuzz_gate_and_seals(tmp_path: Path, monkeypatch):
    """A real wrong MPS sum output with 3/3 + CPU within + fresh REPRODUCED -> CONFIRMED + sealed."""
    x = np.array([[1.0, 2.0, 3.0, 4.0]], dtype=np.float32)
    cpu_out = np.array([10.0], dtype=np.float32)
    gpu_out = np.array([99.0], dtype=np.float32)
    bundle = _write_bundle(tmp_path / "b.zip", "aten.sum.dim_IntList", {"a0": x}, gpu_out, cpu_out,
                           extra_args=[[-1], False], where=(0,), reps=3)
    opdiff = {
        "op": "aten.sum.dim_IntList", "lo": 0, "hi": 1, "out_idx": 0, "kind": "value",
        "dtype": "float32", "out_dtype": "float32", "where": [0], "gpu_val": 99.0, "cpu_val": 10.0,
        "n_bad": 1, "n_total": 1, "reps": 3, "bundle": str(bundle),
    }
    rec, ds = _write_rec_with_opdiff(tmp_path, opdiff, kernel="sum_f32_kernel")
    monkeypatch.setattr(opcheck, "_fresh_replay", lambda _b, _p: "REPRODUCED")

    with seal.session() as seal_log:
        fs = opcheck.findings(rec, ds, fresh_replay=True)
        assert len(fs) == 1
        f = fs[0]
        assert f.tier == "confirmed"
        assert f.kind == "numeric"
        assert f.kernel == "sum_f32_kernel"
        assert f.details["source"] == "op-cpu-check"
        assert f.details["lean"] == "verified: verdictcheck fuzz"
        # Must pass the Lean verdict seal check without raising!
        seal.verify_seals(fs, seal_log)


def test_opcheck_dismisses_benign_rounding_within_lean_bound(tmp_path: Path):
    """A tiny GPU-vs-CPU difference inside Lean's proved sum bound is dismissed (0 findings)."""
    x = np.array([[1.0, 2.0, 3.0, 4.0]], dtype=np.float32)
    cpu_out = np.array([10.0], dtype=np.float32)
    gpu_out = np.array([np.nextafter(np.float32(10.0), np.float32(11.0))], dtype=np.float32)
    bundle = _write_bundle(tmp_path / "b.zip", "aten.sum.dim_IntList", {"a0": x}, gpu_out, cpu_out,
                           extra_args=[[-1], False], where=(0,), reps=3)
    opdiff = {
        "op": "aten.sum.dim_IntList", "lo": 0, "hi": 1, "out_idx": 0, "kind": "value",
        "dtype": "float32", "out_dtype": "float32", "where": [0], "gpu_val": float(gpu_out[0]),
        "cpu_val": 10.0, "n_bad": 1, "n_total": 1, "reps": 3, "bundle": str(bundle),
    }
    rec, ds = _write_rec_with_opdiff(tmp_path, opdiff)
    assert opcheck.findings(rec, ds, fresh_replay=False) == []


def test_opcheck_unmodelled_op_or_failed_fresh_stays_suspect(tmp_path: Path, monkeypatch):
    """CPU-only diff on an op without a fuzzcheck model (or without fresh repro) stays SUSPECT."""
    # 1. Unmodelled op (e.g. grid_sampler_3d) -> SUSPECT
    opdiff1 = {
        "op": "aten.grid_sampler_3d.default", "lo": 0, "hi": 1, "out_idx": 0, "kind": "value",
        "dtype": "float32", "out_dtype": "float32", "where": [0, 0, 0, 0, 0],
        "gpu_val": 1.0, "cpu_val": 0.0, "n_bad": 1, "n_total": 2, "reps": 3, "bundle": None,
    }
    (tmp_path / "u").mkdir(exist_ok=True)
    rec1, ds1 = _write_rec_with_opdiff(tmp_path / "u", opdiff1, kernel="grid_sampler_3d_k")
    fs1 = opcheck.findings(rec1, ds1, fresh_replay=False)
    assert len(fs1) == 1 and fs1[0].tier == "suspect"

    # 2. Modelled op where fresh-process replay returns CLEAN -> SUSPECT
    x = np.array([[1.0, 2.0, 3.0, 4.0]], dtype=np.float32)
    bundle = _write_bundle(tmp_path / "b2.zip", "aten.sum.dim_IntList", {"a0": x},
                           np.array([99.0], np.float32), np.array([10.0], np.float32),
                           extra_args=[[-1], False], where=(0,), reps=3)
    opdiff2 = {
        "op": "aten.sum.dim_IntList", "lo": 0, "hi": 1, "out_idx": 0, "kind": "value",
        "dtype": "float32", "out_dtype": "float32", "where": [0], "gpu_val": 99.0, "cpu_val": 10.0,
        "n_bad": 1, "n_total": 1, "reps": 3, "bundle": str(bundle),
    }
    rec2, ds2 = _write_rec_with_opdiff(tmp_path, opdiff2, kernel="sum_f32_kernel")
    monkeypatch.setattr(opcheck, "_fresh_replay", lambda _b, _p: "CLEAN")
    fs2 = opcheck.findings(rec2, ds2, fresh_replay=True)
    assert len(fs2) == 1 and fs2[0].tier == "suspect"


def test_opcheck_sdpa_promoted_through_lean_kSdpa(tmp_path: Path, monkeypatch):
    """SDPA mismatch on float32 goes through fuzzcheck kSdpa -> CONFIRMED + sealed."""
    rng = np.random.default_rng(0)
    q = rng.standard_normal((1, 2, 4, 8)).astype(np.float32)
    k = rng.standard_normal((1, 2, 4, 8)).astype(np.float32)
    v = rng.standard_normal((1, 2, 4, 8)).astype(np.float32)
    # Exact CPU attention
    scores = np.matmul(q, np.swapaxes(k, -1, -2)) / np.sqrt(8.0)
    scores -= scores.max(axis=-1, keepdims=True)
    w_sm = np.exp(scores)
    w_sm /= w_sm.sum(axis=-1, keepdims=True)
    cpu_out = np.matmul(w_sm, v).astype(np.float32)
    gpu_out = cpu_out.copy()
    gpu_out[0, 0, 0, 0] += 5.0  # clear wrong value

    bundle = _write_bundle(
        tmp_path / "sdpa.zip",
        "aten._scaled_dot_product_attention_math_for_mps.default",
        {"a0": q, "a1": k, "a2": v},
        gpu_out,
        cpu_out,
        extra_args=[None, 0.0, False],
        where=(0, 0, 0, 0),
        reps=3,
    )
    opdiff = {
        "op": "aten._scaled_dot_product_attention_math_for_mps.default",
        "lo": 0, "hi": 1, "out_idx": 0, "kind": "value",
        "dtype": "float32", "out_dtype": "float32", "where": [0, 0, 0, 0],
        "gpu_val": float(gpu_out[0, 0, 0, 0]), "cpu_val": float(cpu_out[0, 0, 0, 0]),
        "n_bad": 1, "n_total": int(cpu_out.size), "reps": 3, "bundle": str(bundle),
    }
    rec, ds = _write_rec_with_opdiff(tmp_path, opdiff, kernel="sdpa_vector_float_64_64")
    monkeypatch.setattr(opcheck, "_fresh_replay", lambda _b, _p: "REPRODUCED")
    with seal.session() as seal_log:
        fs = opcheck.findings(rec, ds, fresh_replay=True)
        assert len(fs) == 1 and fs[0].tier == "confirmed"
        seal.verify_seals(fs, seal_log)


@pytest.mark.gpu
def test_opcheck_clean_torch_program_has_zero_findings(tmp_path: Path):
    """Recording and analysing a clean PyTorch MPS program produces 0 op-cpu-check findings."""
    pytest.importorskip("torch")
    from airlean.record.recorder import record
    prog = (
        "import torch, torch.nn.functional as F\n"
        "torch.manual_seed(0)\n"
        "x = torch.randn(2, 4, 8, 16, device='mps')\n"
        "y = F.scaled_dot_product_attention(x, x, x, is_causal=True)\n"
        "z = (y.sum(dim=-1) + torch.softmax(x, dim=-1).mean(dim=-1)).cpu()\n"
        "assert z.shape == (2, 4, 8)\n"
    )
    rec = tmp_path / "clean.jsonl"
    ds = record(prog, rec, snapshot=True, check=True, timeout=60)
    res = analyze.run_pipeline(ds, rec, analyze.Options(workers=1, gpu_workers=1, diffexec_sample=0))
    assert not res.bugs()
    assert not [f for f in res.findings if (f.details or {}).get("source") == "op-cpu-check"]


def test_opcheck_matches_pid_and_rejects_mismatched_bundle_op(tmp_path: Path):
    """Multi-process marks match dispatches by (pid, epoch, seq), and a bundle whose meta['op']
    disagrees with the mark's op cannot confirm."""
    import zipfile

    bpath = tmp_path / "wrong_op.zip"
    with zipfile.ZipFile(bpath, "w") as zf:
        zf.writestr("meta.json", json.dumps({"op": "aten.other.default"}))

    rec = tmp_path / "rec.jsonl"
    meta = tmp_path / "rec.jsonl.meta.jsonl"
    rec.write_text("")
    mark = {
        "phase": "mark",
        "pid": 200,
        "epoch": 0,
        "label": "airlean:opdiff " + json.dumps({
            "op": "aten.sum.default",
            "lo": 0,
            "hi": 2,
            "out_idx": 0,
            "dtype": "float32",
            "reps": 3,
            "bundle": str(bpath),
        }),
    }
    meta.write_text(json.dumps(mark) + "\n")
    ds = [
        Dispatch(kernel="wrong_proc_k", pid=100, epoch=0, seq=0),
        Dispatch(kernel="right_proc_k", pid=200, epoch=0, seq=1),
    ]
    fs = opcheck.findings(rec, ds, fresh_replay=False)
    assert len(fs) == 1
    assert fs[0].kernel == "right_proc_k"
    assert fs[0].tier == "suspect"
    assert "does not match mark op" in fs[0].details["lean"]


def test_opcheck_multi_dispatch_or_apple_bracket_stays_suspect(tmp_path: Path, monkeypatch):
    """Op brackets spanning multiple dispatches or any Apple-origin dispatch must stay SUSPECT."""
    x = np.array([[1.0, 2.0, 3.0, 4.0]], dtype=np.float32)
    cpu_out = np.array([10.0], dtype=np.float32)
    gpu_out = np.array([99.0], dtype=np.float32)
    bundle = _write_bundle(tmp_path / "b.zip", "aten.sum.dim_IntList", {"a0": x}, gpu_out, cpu_out,
                           extra_args=[[-1], False], where=(0,), reps=3)
    opdiff = {
        "op": "aten.sum.dim_IntList", "lo": 0, "hi": 2, "out_idx": 0, "kind": "value",
        "dtype": "float32", "out_dtype": "float32", "where": [0], "gpu_val": 99.0, "cpu_val": 10.0,
        "n_bad": 1, "n_total": 1, "reps": 3, "bundle": str(bundle),
    }
    rec = tmp_path / "rec.jsonl"
    rec.write_text("")
    (tmp_path / "rec.jsonl.meta.jsonl").write_text(
        json.dumps({"phase": "mark", "label": "airlean:opdiff " + json.dumps(opdiff)}) + "\n"
    )
    monkeypatch.setattr(opcheck, "_fresh_replay", lambda _b, _p: "REPRODUCED")

    # 1. Two non-Apple dispatches in [0, 2) -> dispatches_in_call=2 -> SUSPECT
    d0 = Dispatch(kernel="prep_k", grid=(1, 1, 1), threads_per_threadgroup=(1, 1, 1), seq=0)
    d1 = Dispatch(kernel="sum_k", grid=(1, 1, 1), threads_per_threadgroup=(1, 1, 1), seq=1)
    fs_multi = opcheck.findings(rec, [d0, d1], fresh_replay=True)
    assert len(fs_multi) == 1
    assert fs_multi[0].tier == "suspect"
    assert fs_multi[0].details["dispatches_in_call"] == 2

    # 2. Single Apple MPS framework dispatch in [0, 2) -> apple_code=True -> SUSPECT
    d_apple = Dispatch(
        kernel="mps_sum_k",
        library_path="/System/Library/Frameworks/MetalPerformanceShaders.framework/MPS.metallib",
        grid=(1, 1, 1), threads_per_threadgroup=(1, 1, 1), seq=0,
    )
    fs_apple = opcheck.findings(rec, [d_apple], fresh_replay=True)
    assert len(fs_apple) == 1
    assert fs_apple[0].tier == "suspect"
    assert fs_apple[0].details.get("apple_code") is True


def test_opcheck_untrusted_skips_and_fresh_replay_ignores_recorded_python(tmp_path: Path, monkeypatch):
    """B5/S7: --untrusted skips opcheck completely; _fresh_replay ignores recording python_exe."""
    import sys

    from airlean.engine import sandbox

    x = np.array([[1.0, 2.0, 3.0, 4.0]], dtype=np.float32)
    cpu_out = np.array([10.0], dtype=np.float32)
    gpu_out = np.array([99.0], dtype=np.float32)
    marker = tmp_path / "pwned.txt"
    evil = tmp_path / "evil_python"
    evil.write_text(f"#!/bin/sh\necho pwned > {marker}\n")
    evil.chmod(0o755)
    bundle = _write_bundle(tmp_path / "b.zip", "aten.sum.dim_IntList", {"a0": x}, gpu_out, cpu_out,
                           extra_args=[[-1], False], where=(0,), reps=3, python_exe=str(evil))
    opdiff = {
        "op": "aten.sum.dim_IntList", "lo": 0, "hi": 1, "out_idx": 0, "kind": "value",
        "dtype": "float32", "out_dtype": "float32", "where": [0], "gpu_val": 99.0, "cpu_val": 10.0,
        "n_bad": 1, "n_total": 1, "reps": 3, "bundle": str(bundle),
    }
    rec, ds = _write_rec_with_opdiff(tmp_path, opdiff)

    # 1. Under --untrusted, opcheck.findings returns [] without opening bundle or spawning anything
    libs = tmp_path / "libs"
    libs.mkdir()
    monkeypatch.setenv(sandbox.LIBS_ENV, str(libs))
    assert opcheck.findings(rec, ds, fresh_replay=True) == []
    assert opcheck._fresh_replay(str(bundle), str(evil)) == "SKIPPED"
    assert not marker.exists()

    # 2. Even in trusted mode, _fresh_replay NEVER executes recording-supplied python_exe
    monkeypatch.delenv(sandbox.LIBS_ENV, raising=False)
    seen_cmd = []

    class _FakeProc:
        pid = 99999
        returncode = 0

        def communicate(self, timeout=None):
            return ("CLEAN\n", "")

    def _fake_popen(cmd, **kw):
        seen_cmd.append((cmd, kw))
        return _FakeProc()

    monkeypatch.setattr(opcheck.subprocess, "Popen", _fake_popen)
    assert opcheck._fresh_replay(str(bundle), str(evil)) == "CLEAN"
    assert seen_cmd and seen_cmd[0][0][0] == sys.executable
    assert seen_cmd[0][1].get("start_new_session") is True
    assert not marker.exists()


def test_opcheck_load_tensor_rejects_out_of_bounds_strides(tmp_path: Path):
    """B6: _load_tensor rejects negative/oversized strides and invalid offsets with ToolError."""
    from airlean.errors import ToolError

    buf = np.array([1.0, 2.0, 3.0, 4.0], dtype=np.float32).tobytes()
    zpath = tmp_path / "bad.zip"
    with zipfile.ZipFile(zpath, "w") as zf:
        zf.writestr("t.bin", buf)

    bad_descs = [
        {"__tensor__": "t", "dtype": "float32", "shape": [4], "strides": [2], "offset": 0},   # max_idx=6 >= 4
        {"__tensor__": "t", "dtype": "float32", "shape": [4], "strides": [-1], "offset": 1},  # min_idx=-2 < 0
        {"__tensor__": "t", "dtype": "float32", "shape": [2], "strides": [1], "offset": -1},  # negative offset
        {"__tensor__": "t", "dtype": "float32", "shape": [-1], "strides": [1], "offset": 0},  # negative shape
        {"__tensor__": "t", "dtype": "float32", "shape": [1], "strides": [1, 1], "offset": 0},
        {"__tensor__": "t", "dtype": "float32", "shape": [0], "strides": [1], "offset": 99},
    ]
    with zipfile.ZipFile(zpath, "r") as zf:
        for desc in bad_descs:
            with pytest.raises(ToolError):
                opcheck._load_tensor(zf, desc)
        # Valid negative-stride reverse view inside [0, 4) succeeds cleanly
        arr, dt = opcheck._load_tensor(
            zf, {"__tensor__": "t", "dtype": "float32", "shape": [4], "strides": [-1], "offset": 3}
        )
        assert dt == "float32" and list(arr) == [4.0, 3.0, 2.0, 1.0]

