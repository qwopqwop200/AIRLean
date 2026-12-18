"""Tests for N7: MLX multimodal/audio targets (`mlx-vlm`, `mlx-audio`/Kokoro) and fp16/bf16 model targets."""
from __future__ import annotations

import ast
import sys
from pathlib import Path

import pytest

from airlean.targets import mlx_multimodal
from airlean.targets.model_sweep import generate_half_precision_sweep, generate_sweep
from airlean.targets.models import TARGETS


def test_models_has_fp16_bf16_and_multimodal_audio_targets():
    expected = {
        "mlx_lm_dense_fp16",
        "mlx_lm_dense_bf16",
        "mlx_vlm_vit_fp16",
        "mlx_vlm_vit_bf16",
        "mlx_audio_kokoro_fp16",
        "mlx_audio_mel_bf16",
        "hf_llama_train_fp16",
        "hf_llama_train_bf16",
    }
    assert expected <= set(TARGETS)
    for name in expected:
        ast.parse(TARGETS[name].program)


def test_half_precision_and_multimodal_sweep_generation():
    specs = generate_half_precision_sweep(12, seed=5, runtimes=("torch", "mlx"), include_multimodal=True)
    assert len(specs) == 12
    assert {s.dtype for s in specs} == {"float16", "bfloat16"}
    fams = {s.family for s in specs}
    assert {"vlm", "audio", "transformer", "conv", "quant_transformer", "conv_mlp"} <= fams
    for s in specs:
        assert s.hits_mod32() or s.hits_mod4(), s.dims
        ast.parse(s.program)

    mlx_mm = generate_sweep(8, seed=3, runtimes=("mlx",), dtypes=("bfloat16",), include_multimodal=True)
    assert all(s.dtype == "bfloat16" and s.runtime == "mlx" for s in mlx_mm)
    assert {"vlm", "audio"} <= {s.family for s in mlx_mm}


def test_mlx_multimodal_list_and_classifiers(capsys):
    assert mlx_multimodal.classify_multimodal_kernel("irfft_radix2_32") == "fft"
    assert mlx_multimodal.classify_multimodal_kernel("implicit_gemm_conv2d_f16") == "conv"
    assert mlx_multimodal.classify_multimodal_kernel("sdpa_vector_bf16") == "attention"
    assert mlx_multimodal.classify_multimodal_kernel("affine_qmm_4bit") == "quant"
    assert mlx_multimodal.classify_multimodal_kernel("steel_gemm_f16") == "matmul"
    assert mlx_multimodal.classify_multimodal_kernel("rms_norm_bf16") == "norm"

    assert mlx_multimodal.main(["--list"]) == 0
    out = capsys.readouterr().out
    assert "vlm_vit_fp16" in out and "audio_kokoro_fp16" in out and "audio_mel_bf16" in out


@pytest.mark.gpu
def test_mlx_multimodal_live_vlm_and_kokoro_audio_on_m4_pro(tmp_path: Path):
    """Record and analyse real MLX ViT VLM (fp16) and Kokoro-style Audio vocoder (fp16) on Apple Silicon."""
    pytest.importorskip("mlx.core")

    for wname, expected_family in (("vlm_vit_fp16", "conv"), ("audio_kokoro_fp16", "fft")):
        rec_path = tmp_path / f"{wname}.jsonl"
        rec = mlx_multimodal.record_program(
            mlx_multimodal.workload_program(wname),
            rec_path,
            python=sys.executable,
            timeout=120.0,
        )
        assert rec["program_ok"], rec
        assert rec["dispatches"] >= 5, rec
        assert expected_family in rec["families"], rec["families"]

        summary = mlx_multimodal.analyze_recording(
            rec_path, gpu=True, sem=True, workers=2, sem_time_limit=3.0, max_per_kernel=1
        )
        assert summary["dispatches"] >= 5 and summary["selected"] >= 1
        unexpected = [
            f for f in summary["findings"]
            if f["tier"] in ("confirmed", "definite") and not f["details"].get("known_bugs")
        ]
        assert not unexpected, f"unexpected findings on {wname}: {unexpected}"
