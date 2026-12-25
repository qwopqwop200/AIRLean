"""Registry of measured Apple GPU hardware assumptions and Lean `hazard_assumptions` bridge."""
from __future__ import annotations

from dataclasses import make_dataclass
from typing import Any

from airlean.hw.registry import HardwareLimits
from airlean.lean import corecmd

Fact = make_dataclass(
    "Fact", ["value", "what", ("results", tuple, ()), ("docs", str, ""), ("literal", str, "")], frozen=True)
_L = HardwareLimits()
SIMD_WIDTH = _L.simd_width
MAX_THREADS_PER_THREADGROUP = _L.max_threads_per_threadgroup
TG_MEMORY_API_LIMIT = _L.tg_memory_api_limit
TG_MEMORY_WORKS = _L.tg_memory_works
UDIV_CONST_WRONG_FROM = (1 << 32) - 128
GRID_AXIS_WRAP = _L.grid_axis_wrap

REGISTRY: dict[str, Fact] = {k: Fact(*v) for k, v in {
    "SIMD_WIDTH": (SIMD_WIDTH, "SIMD", ("execution.partial_threadgroups/1d", "limits/device"),
                   "1.1", r"\bSIMD\w*\s*=\s*32\b"),
    "MAX_THREADS_PER_THREADGROUP": (
        MAX_THREADS_PER_THREADGROUP, "max TG", ("limits/device", "hazards.limits"), "6",
        r"\w*MAX_THREADS\w*\s*=\s*1024\b"),
    "TG_MEMORY_API_LIMIT": (TG_MEMORY_API_LIMIT, "TG API", ("limits/device",), "6", r"\w*TG_MEMORY\w*\s*=\s*32768\b"),
    "TG_MEMORY_WORKS": (TG_MEMORY_WORKS, "TG works", ("hazards.limits",), "6", r"\w*TG_MEMORY\w*\s*=\s*65536\b"),
    "UDIV_CONST_WRONG_FROM": (
        UDIV_CONST_WRONG_FROM, "udiv const", ("anomalies/udiv_constant_dividend",), "4.10",
        r"\(1 << 32\) - 128|4294967168"),
    "GRID_AXIS_WRAP": (GRID_AXIS_WRAP, "grid wrap", ("limits/grid",), "6"),
    "POPCOUNT_SELECT_ALL_ONES": ("half the width", "popcount", ("anomalies/popcount_all_ones",), "4.12"),
    "BF16_UNIFORM_CONVERSION": ("IEEE half bits", "bf16 conv", ("anomalies/bf16_uniform_conversion",), "4.8"),
    "HALF_MINMAX_CONSTANT": ("round toward zero", "half minmax", ("anomalies/half_minmax_constant",), "4.1"),
    "FP32_ROUNDING": ("nearest even", "fp32 round", ("fp.arithmetic/f32_safe",), "4.1"),
    "FAST_DIV_MAX_ULP": (1.74, "fast div", ("fp.arithmetic/f32_fast/div", "fp.rcp_model"), "4.1"),
    "NARROW_SQRT_RCP": ("1 ulp", "narrow math", ("fp.half_math_exhaustive",), "4.1"),
    "MATH_FUNCTIONS_ULP": ("a few ulp", "math ULP", ("fp.math_ulp",), "4.6"),
    "FP32_DENORMALS_FLUSHED": (True, "denormals", ("fp.denormals",), "4.3"),
    "CANONICAL_NAN": ({"float": 0x7FC00000, "half": 0x7E00, "bfloat": 0x7FC0}, "NaN", ("fp.nan",), "4.5"),
    "MINMAX_TIES": ("second operand", "ties", ("fp.nan/safe/fmin(p,1)", "anomalies/minmax_folded_tie"), "4.4"),
    "DOT_FMA_CHAIN": ("fma(a3, b3, fma(a2, b2, fma(a1, b1, a0 * b0)))", "dot", ("intrinsics/dot_fma_chain",), "4.14"),
    "NEXTAFTER_BITS": ("bit step, no flush", "nextafter", ("intrinsics/nextafter_bits",), "4.14"),
    "MADSAT_ZERO_ANOMALY": (0, "madsat 0", ("intrinsics/madsat_zero",), "4.15"),
    "INT_DIV_BY_ZERO": ({"sdiv": (-1, 0, 1), "udiv": (0xFFFFFFFF, 0), "rem": "dividend"},
                        "div/0", ("intrinsics/int_div_zero",), "4.16"),
    "SIMDGROUP_MATRIX_MAC": ("forward fma chain; signed origin", "sg MAC", ("intrinsics/simdgroup_matrix",), "4.17"),
    "SIMDGROUP_BARRIER": ("intra-SIMD-group visible; exited lanes do not block",
                          "sg bar", ("intrinsics/simdgroup_barrier",), "1.4"),
    "UNINIT_READS_ZERO": (0, "uninit 0", ("oob.no_validation/initial_contents",), "3.3"),
    "WEAK_MESSAGE_PASSING": ("20-31%", "weak MP", ("memory.message_passing/plain_data+relaxed_atomic_flag",), "2"),
    "NO_FORWARD_PROGRESS": (True, "no progress", ("execution.forward_progress/all_wait_for_last",), "1.3"),
    "PACKED_FLOAT_FORMAT": ("OCP E4M3FN/E5M2/E2M1 RNE", "packed fp",
                            ("packed.numerics/e4m3fn", "packed.numerics/e5m2", "packed.numerics/fp4_e2m1"), "4.18"),
    "MX_MATMUL2D_SCALE": ("UE8M0 2^(e-127); 0->0 FTZ, 255->+Inf", "MX",
                          ("packed.numerics/ue8m0", "packed.mx_matmul2d"), "4.18"),
    "MTL4_ORDERING": ("intra, cross-encoder, cross-CB, cross-queue overlap (49-50/50); vis=0 barriers 0/50",
                      "MTL4", ("hazards.ordering_mtl4",), "6"),
}.items()}


def hazard_assumptions(path: str | None = None, *, events: list[dict[str, Any]] | None = None,
                       gpu_family: str = "", macos: str = "", macos_build: str = "", gpu: str = "") -> dict[str, Any]:
    extra = {"path": path} if path is not None else {"events": events} if events is not None else {}
    return corecmd.ask("hazardextcmd", "hazard_assumptions", gpu_family=gpu_family, macos=macos,
                       macos_build=macos_build, gpu=gpu, **extra)
