"""Registry of hardware assumptions.

Every measured fact about Apple GPUs that the interpreter or an oracle relies on, with where
it came from: the probe result in eval/research/results.json ("probe key/sub key", rerun with
`eval/research/run_probes.py`) and the section of docs/apple-gpu.md that explains it. Baseline
hardware profiles live in `airlean/hw/profiles/*.json` (via `airlean.hw.registry` / `doctor.TESTED`).
Code that needs one of the values imports the constant from here (tests/lean/test_assumptions.py
checks the sources and that no module redefines a listed literal).
"""
from __future__ import annotations

from dataclasses import dataclass

from airlean.hw.registry import HardwareLimits


@dataclass(frozen=True)
class Fact:
    value: object
    what: str
    results: tuple = ()     # eval/research/results.json paths: "probe key/sub key/..."
    docs: str = ""          # docs/apple-gpu.md section number ("4.10")
    literal: str = ""       # regex of a definition that must not appear outside this module


_BASE_LIMITS = HardwareLimits()
SIMD_WIDTH = _BASE_LIMITS.simd_width
MAX_THREADS_PER_THREADGROUP = _BASE_LIMITS.max_threads_per_threadgroup
TG_MEMORY_API_LIMIT = _BASE_LIMITS.tg_memory_api_limit
TG_MEMORY_WORKS = _BASE_LIMITS.tg_memory_works
UDIV_CONST_WRONG_FROM = (1 << 32) - 128
GRID_AXIS_WRAP = _BASE_LIMITS.grid_axis_wrap

REGISTRY = {
    "SIMD_WIDTH": Fact(
        SIMD_WIDTH, "threads per SIMD-group (threadExecutionWidth); partial groups keep "
        "the inactive lanes", ("execution.partial_threadgroups/1d", "limits/device"), "1.1",
        literal=r"\bSIMD\w*\s*=\s*32\b"),
    "MAX_THREADS_PER_THREADGROUP": Fact(
        MAX_THREADS_PER_THREADGROUP, "threads per threadgroup; a launch above it (or above the "
        "pipeline's maxTotalThreadsPerThreadgroup) is skipped silently",
        ("limits/device", "hazards.limits"), "6", literal=r"\w*MAX_THREADS\w*\s*=\s*1024\b"),
    "TG_MEMORY_API_LIMIT": Fact(
        TG_MEMORY_API_LIMIT, "maxThreadgroupMemoryLength in bytes", ("limits/device",), "6",
        literal=r"\w*TG_MEMORY\w*\s*=\s*32768\b"),
    "TG_MEMORY_WORKS": Fact(
        TG_MEMORY_WORKS, "threadgroup memory in bytes that still works; bytes past it are "
        "not kept, with no error", ("hazards.limits",), "6",
        literal=r"\w*TG_MEMORY\w*\s*=\s*65536\b"),
    "UDIV_CONST_WRONG_FROM": Fact(
        UDIV_CONST_WRONG_FROM, "32-bit udiv / urem with a constant dividend at least this "
        "large is wrong for some small divisors (the quotient is APPROX)",
        ("anomalies/udiv_constant_dividend",), "4.10",
        literal=r"\(1 << 32\) - 128|4294967168"),
    "GRID_AXIS_WRAP": Fact(
        GRID_AXIS_WRAP, "the thread count along one grid axis wraps modulo this: only "
        "ceil((N mod 2^32) / T) threadgroups run along it, with no error",
        ("limits/grid",), "6"),
    "POPCOUNT_SELECT_ALL_ONES": Fact(
        "half the width", "popcount of a selected all-ones value (the count is APPROX)",
        ("anomalies/popcount_all_ones",), "4.12"),
    "BF16_UNIFORM_CONVERSION": Fact(
        "IEEE half bits", "float -> bfloat of a uniform value is sometimes compiled as "
        "float -> half", ("anomalies/bf16_uniform_conversion",), "4.8"),
    "HALF_MINMAX_CONSTANT": Fact(
        "round toward zero", "half(min / max / select) with a float constant half cannot "
        "represent (the conversion is APPROX)", ("anomalies/half_minmax_constant",), "4.1"),
    "FP32_ROUNDING": Fact(
        "nearest even", "fp32 + - * / sqrt fma in safe math are correctly rounded",
        ("fp.arithmetic/f32_safe",), "4.1"),
    "FAST_DIV_MAX_ULP": Fact(
        1.74, "fast-math x / y is a*rcp(b), not correctly rounded (APPROX)",
        ("fp.arithmetic/f32_fast/div", "fp.rcp_model"), "4.1"),
    "NARROW_SQRT_RCP": Fact(
        "1 ulp", "fp32 precise sqrt, rsqrt and 1/x of a converted half or bfloat are not "
        "correctly rounded (APPROX)", ("fp.half_math_exhaustive",), "4.1"),
    "MATH_FUNCTIONS_ULP": Fact(
        "a few ulp", "transcendental functions, precise ones too, are not correctly rounded "
        "(APPROX)", ("fp.math_ulp",), "4.6"),
    "FP32_DENORMALS_FLUSHED": Fact(
        True, "fp32 (and bfloat) arithmetic flushes denormal inputs and outputs",
        ("fp.denormals",), "4.3"),
    "CANONICAL_NAN": Fact(
        {"float": 0x7FC00000, "half": 0x7E00, "bfloat": 0x7FC0}, "NaN results of arithmetic "
        "and conversions (payload and sign dropped)", ("fp.nan",), "4.5"),
    "MINMAX_TIES": Fact(
        "second operand", "fmin / fmax: NaN loses, ties return the second operand (a folded "
        "constant first operand wins; tests/sem/test_sem_hw.py)",
        ("fp.nan/safe/fmin(p,1)", "anomalies/minmax_folded_tie"), "4.4"),
    "DOT_FMA_CHAIN": Fact(
        "fma(a3, b3, fma(a2, b2, fma(a1, b1, a0 * b0)))", "dot() of float and half vectors of "
        "2 to 4 elements (tests/sem/test_sem_intrinsics_hw.py)", ("intrinsics/dot_fma_chain",), "4.14"),
    "NEXTAFTER_BITS": Fact(
        "bit step, no flush", "nextafter() of fp32 and half: a NaN y, then a NaN x, is returned "
        "as it is; x == y returns y (tests/sem/test_sem_intrinsics_hw.py)",
        ("intrinsics/nextafter_bits",), "4.14"),
    "MADSAT_ZERO_ANOMALY": Fact(
        0, "16/32-bit madsat(0, x, c) with a compile-time zero multiplicand returns 0 instead "
        "of c (runtime loaded 0 and 64-bit ulong return c)",
        ("intrinsics/madsat_zero",), "4.15"),
    "INT_DIV_BY_ZERO": Fact(
        {"sdiv": (-1, 0, 1), "udiv": (0xFFFFFFFF, 0), "rem": "dividend"},
        "integer division and remainder by zero do not trap and return fixed values",
        ("intrinsics/int_div_zero",), "4.16"),
    "SIMDGROUP_MATRIX_MAC": Fact(
        "forward fma chain; signed origin", "simdgroup_multiply_accumulate uses a forward fp32 "
        "FMA chain over k=0..7; simdgroup_load/store sign-extend origin/stride and ignore extent",
        ("intrinsics/simdgroup_matrix",), "4.17"),
    "SIMDGROUP_BARRIER": Fact(
        "intra-SIMD-group visible; exited lanes do not block", "simdgroup_barrier orders "
        "threadgroup and device memory across lanes of one SIMD-group without hanging on exited lanes",
        ("intrinsics/simdgroup_barrier",), "1.4"),
    "UNINIT_READS_ZERO": Fact(
        0, "uninitialised threadgroup and thread memory reads as 0",
        ("oob.no_validation/initial_contents",), "3.3"),
    "WEAK_MESSAGE_PASSING": Fact(
        "20-31%", "plain data published by a relaxed atomic flag is seen stale across "
        "threadgroups", ("memory.message_passing/plain_data+relaxed_atomic_flag",), "2"),
    "NO_FORWARD_PROGRESS": Fact(
        True, "when many threadgroups spin on a later threadgroup, early ones can fail to see its write",
        ("execution.forward_progress/all_wait_for_last",), "1.3"),
    "PACKED_FLOAT_FORMAT": Fact(
        "OCP E4M3FN/E5M2/E2M1 RNE", "Metal 4.1 packed float pack/unpack matches OCP E4M3FN "
        "(0x7f NaN, ±Inf saturates to ±448), E5M2 (0x7e NaN, sat/nosat overflow), and FP4 E2M1 "
        "(low nibble = even lane, NaN -> +0.0)",
        ("packed.numerics/e4m3fn", "packed.numerics/e5m2", "packed.numerics/fp4_e2m1"), "4.18"),
    "MX_MATMUL2D_SCALE": Fact(
        "UE8M0 2^(e-127); 0->0 FTZ, 255->+Inf", "Metal 4.1 MX matmul2d 32-element block scales "
        "decode e in 1..254 bit-exactly as 2^(e-127), e=0 flushes to 0, e=255 acts as +Inf "
        "(0*Inf->NaN); FP4 MX matmul2d is bit-exact while FP8 MX accumulation is APPROX",
        ("packed.numerics/ue8m0", "packed.mx_matmul2d"), "4.18"),
    "MTL4_ORDERING": Fact(
        "intra, cross-encoder, cross-CB, cross-queue overlap (49-50/50); vis=0 barriers 0/50",
        "Metal 4 compute dispatches without barriers/fences/events overlap in RAW/WAR/WAW even on "
        "tracked buffers across encoders, command buffers, and queues; vis=0 barriers never "
        "overlapped on M4 Pro",
        ("hazards.ordering_mtl4",), "6"),
}
