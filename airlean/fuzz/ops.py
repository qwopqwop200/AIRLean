"""Op catalog: registry of OpSpecs for MLX (mx.*, GPU stream) and PyTorch (device='mps').

Families (modules): ops_elem (unary/binary/int), ops_reduce (reductions/scans), ops_nn (softmax,
norms, rope, sdpa), ops_linalg (matmul/addmm/conv), ops_index (sort/topk/gather/scatter/search),
ops_misc (fft, quantize), ops_promote (dtype promotion); ops_mlx_extra, ops_mlx_extra2,
ops_mlx_grad, ops_cov_mlx (MLX only); ops_torch_extra, ops_torch_grad, ops_torch_big, ops_inplace,
ops_act_grad, ops_cov_torch (torch only); ops_candle (Rust candle). Each module's build() registers
its ops; a (lib, name) may be registered once.
"""
from __future__ import annotations

import importlib

from .opbase import REGISTRY

MODULES = ("ops_elem", "ops_reduce", "ops_nn", "ops_linalg", "ops_index", "ops_misc", "ops_promote",
           "ops_torch_extra", "ops_mlx_extra", "ops_mlx_extra2", "ops_mlx_grad", "ops_torch_grad",
           "ops_torch_big", "ops_inplace", "ops_act_grad", "ops_cov_torch", "ops_cov_mlx",
           "ops_candle")
_BUILT = False


def registry() -> dict:
    global _BUILT
    if not _BUILT:
        for m in MODULES:
            importlib.import_module(f"airlean.fuzz.{m}").build()
        _BUILT = True
    return REGISTRY


def get(lib: str, name: str):
    return registry()[(lib, name)]
