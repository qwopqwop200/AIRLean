"""Tests for multi-threaded PyTorch TLS hook mode, large/truncated kernel source marks,
MLX np.asarray/synchronize hook coverage, and hardened-runtime child reporting."""
from __future__ import annotations

import json
import os
import subprocess
import sys
from pathlib import Path

import pytest

from airlean.dispatch import load_jsonl
from airlean.record.reader import gaps
from airlean.record.recorder import ensure_built, record, recorder_env


@pytest.mark.gpu
def test_pytorch_worker_thread_records_extents_and_sites(tmp_path: Path):
    torch = pytest.importorskip("torch")
    if not torch.backends.mps.is_available():
        pytest.skip("MPS not available")
    prog = tmp_path / "mt_torch.py"
    prog.write_text(
        "import threading, torch\n"
        "def worker():\n"
        "    x = torch.arange(10, dtype=torch.float32, device='mps')\n"
        "    y = torch.sin(x)\n"
        "    torch.mps.synchronize()\n"
        "    assert float(y[0].cpu()) == 0.0\n"
        "t = threading.Thread(target=worker)\n"
        "t.start()\n"
        "t.join()\n"
    )
    rec = tmp_path / "mt_torch.jsonl"
    ds = record([sys.executable, str(prog)], rec, extents=True)
    assert ds, "expected MPS dispatches from worker thread"
    with_extent = [d for d in ds if any(b.extent_src == "torch-input" for b in d.buffers)]
    assert with_extent, f"worker thread dispatches lost torch-input extents: {ds}"
    with_site = [d for d in ds if isinstance(d.extra.get("python"), dict) and "mt_torch.py" in d.extra["python"].get("at", "")]
    assert with_site, f"worker thread dispatches lost Python call sites: {[d.extra.get('python') for d in ds]}"


@pytest.mark.gpu
def test_mlx_numpy_eval_and_truncated_source_origin(tmp_path: Path):
    pytest.importorskip("mlx.core")
    pad = ("// " + "x" * 100 + "\n") * 2700  # > 260 KiB (> 256 KiB inline cap)
    src = f"{pad}uint idx = thread_position_in_grid.x;\nout[idx] = inp[idx] + 1.0f;\n"
    out_npy = tmp_path / "y.npy"
    prog = tmp_path / "mlx_d11.py"
    prog.write_text(
        "import mlx.core as mx\n"
        f"SRC = {src!r}\n"
        "k = mx.fast.metal_kernel(name='big_d11', input_names=['inp'], output_names=['out'], source=SRC)\n"
        "x = mx.arange(16, dtype=mx.float32)\n"
        "y = k(inputs=[x], grid=(16, 1, 1), threadgroup=(16, 1, 1), output_shapes=[(16,)], output_dtypes=[mx.float32])[0]\n"
        f"mx.save({str(out_npy)!r}, y)\n"
    )
    rec = tmp_path / "mlx_d11.jsonl"
    ds = record([sys.executable, str(prog)], rec, extents=True)
    big = [d for d in ds if "big_d11" in d.kernel]
    assert big, f"expected big_d11 kernel dispatch, got {[d.kernel for d in ds]}"
    meta_lines = [json.loads(line) for line in Path(f"{rec}.meta.jsonl").read_text().splitlines() if line.strip()]
    kmarks = [m["label"] for m in meta_lines if m.get("phase") == "mark" and str(m.get("label", "")).startswith("airlean:kernel ")]
    assert kmarks, "expected airlean:kernel mark for >256 KiB shader source"
    kpayload = json.loads(kmarks[0][len("airlean:kernel "):])
    assert kpayload.get("truncated") is True
    assert kpayload.get("source_sha256")
    assert kpayload.get("source_len", 0) > (1 << 18)
    # Also verify mx.save triggered Python call site recording.
    with_save_site = [d for d in ds if isinstance(d.extra.get("python"), dict)
                      and d.extra["python"].get("via") == "mx.save"]
    assert with_save_site, f"expected Python eval site from mx.save, got {[d.extra.get('python') for d in ds]}"


@pytest.mark.gpu
def test_hardened_child_process_emits_unrecorded_child_note(tmp_path: Path):
    ensure_built()
    c_src = tmp_path / "noop.c"
    c_src.write_text("int main(void) { return 0; }\n")
    hardened_bin = tmp_path / "hardened_child"
    plain_bin = tmp_path / "plain_child"
    subprocess.run(["clang", "-O1", str(c_src), "-o", str(hardened_bin)], check=True, timeout=120)
    subprocess.run(["clang", "-O1", str(c_src), "-o", str(plain_bin)], check=True, timeout=120)
    subprocess.run(["codesign", "--force", "--options", "runtime", "--sign", "-", str(hardened_bin)], check=True, timeout=120)
    subprocess.run(["codesign", "--force", "--sign", "-", str(plain_bin)], check=True, timeout=120)

    rec = tmp_path / "hardened.jsonl"
    env = recorder_env(rec, os.environ, snapshot=False)
    child_script = (
        f"import subprocess\n"
        f"subprocess.run([{str(hardened_bin)!r}], check=True)\n"
        f"subprocess.run([{str(plain_bin)!r}], check=True)\n"
    )
    proc = subprocess.run([sys.executable, "-c", child_script], env=env, capture_output=True, text=True, timeout=30)
    assert proc.returncode == 0, proc.stderr

    meta_lines = [json.loads(line) for line in Path(f"{rec}.meta.jsonl").read_text().splitlines() if line.strip()]
    unrec = [m for m in meta_lines if m.get("phase") == "note" and m.get("what") == "unrecorded-child"]
    hardened_notes = [m for m in unrec if m.get("why") == "hardened" and str(hardened_bin) in m.get("path", "")]
    assert hardened_notes, f"expected hardened unrecorded-child note, got: {unrec}"
    plain_hardened = [m for m in unrec if m.get("why") == "hardened" and str(plain_bin) in m.get("path", "")]
    assert not plain_hardened, f"ad-hoc plain binary should not be flagged hardened: {plain_hardened}"

    g = gaps(rec, load_jsonl(rec))
    assert any("hardened runtime" in msg for msg in g), g
