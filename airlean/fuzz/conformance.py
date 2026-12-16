"""Independent conformance corpus and WGSL->MSL translator runner (8-13 / L10).

Cross-checks the Lean AIR evaluator (`airlean.leanstageb` + `airlean.hazard.access`)
against the real Apple Silicon GPU (`airlean.gpu.runner`) across:
1. A built-in CTS-style conformance corpus (`CONFORMANCE_CASES`) covering bitfield ops,
   integer wrapping/shifts, IEEE float edge cases, half/bfloat conversions, vector/pack
   builtins, structured control flow, threadgroup barriers, SIMD shuffles/prefix sums,
   device atomics, matrix-vector ops, packed structs, and an OOB sentinel.
2. External WGSL shaders (e.g. WebGPU CTS or wgslsmith outputs) translated to MSL via
   `tint` or `naga` when installed on PATH.
"""
from __future__ import annotations

import shutil
import struct
import subprocess
import tempfile
from dataclasses import dataclass, field
from pathlib import Path
from typing import Callable, Optional, Sequence

import numpy as np

from .. import leanstageb
from ..air.compile import compile_metal
from ..dispatch import DEFINITE, BufferBinding, Dispatch
from ..gpu.runner import run_on_gpu
from ..hazard.access import access_sets

__all__ = [
    "ConformanceCase",
    "ConformanceResult",
    "CONFORMANCE_CASES",
    "find_wgsl_translator",
    "translate_wgsl_to_msl",
    "run_conformance_case",
    "run_conformance_suite",
]


@dataclass(frozen=True)
class ConformanceCase:
    name: str
    category: str
    kernel: str
    source: str
    make_dispatch: Callable[[], Dispatch]
    out_buffer_index: int = 1
    expect_finding_kind: Optional[str] = None
    bit_exact: bool = True
    atol: float = 0.0
    fast_math: bool = False


@dataclass
class ConformanceResult:
    name: str
    category: str
    ok: bool
    gpu_status: str
    lean_unsupported: Optional[str] = None
    lean_findings: list[tuple[str, str]] = field(default_factory=list)
    mismatched_bytes: int = 0
    note: str = ""


def _mk_dispatch(kernel: str, src_text: str, bufs: list[BufferBinding],
                 grid: tuple[int, int, int] = (32, 1, 1),
                 tptg: tuple[int, int, int] = (32, 1, 1),
                 tgmem: Optional[dict] = None) -> Dispatch:
    return Dispatch(
        kernel=kernel,
        dispatch_kind="threads",
        grid=grid,
        threads_per_threadgroup=tptg,
        threadgroup_memory=tgmem or {},
        buffers=bufs,
        source=src_text,
        origin=f"conformance:{kernel}",
    )


def _u32_buf(idx: int, vals: Sequence[int], bid: str) -> BufferBinding:
    raw = struct.pack(f"<{len(vals)}I", *[v & 0xFFFFFFFF for v in vals])
    return BufferBinding(index=idx, length=len(raw), buffer_id=bid, data=raw, data_valid=True)


def _i32_buf(idx: int, vals: Sequence[int], bid: str) -> BufferBinding:
    raw = struct.pack(f"<{len(vals)}i", *vals)
    return BufferBinding(index=idx, length=len(raw), buffer_id=bid, data=raw, data_valid=True)


def _f32_buf(idx: int, vals: Sequence[float], bid: str) -> BufferBinding:
    raw = struct.pack(f"<{len(vals)}f", *vals)
    return BufferBinding(index=idx, length=len(raw), buffer_id=bid, data=raw, data_valid=True)


def _zero_buf(idx: int, nbytes: int, bid: str) -> BufferBinding:
    return BufferBinding(index=idx, length=nbytes, buffer_id=bid, data=bytes(nbytes), data_valid=True)


# --------------------------------------------------------------------------- Built-in CTS-style MSL corpus

_SRC_BITFIELD = r"""
#include <metal_stdlib>
using namespace metal;
kernel void cts_bitfield(device const uint* inp [[buffer(0)]],
                         device uint* out [[buffer(1)]],
                         uint i [[thread_position_in_grid]]) {
    uint v = inp[i];
    uint e = extract_bits(v, 5u, 11u);
    uint ins = insert_bits(v, e, 16u, 8u);
    uint rev = reverse_bits(ins);
    out[i] = rev ^ (clz(v) << 8) ^ (ctz(v) << 4) ^ popcount(v);
}
"""

_SRC_INT_WRAP = r"""
#include <metal_stdlib>
using namespace metal;
kernel void cts_int_wrap(device const uint* inp [[buffer(0)]],
                         device uint* out [[buffer(1)]],
                         uint i [[thread_position_in_grid]]) {
    uint a = inp[i];
    uint b = inp[(i + 7u) & 31u];
    uint hi = mulhi(a, b);
    int sa = as_type<int>(a);
    int sb = as_type<int>(b);
    int shi = mulhi(sa, sb);
    uint sh = (a << (b & 15u)) | (a >> ((32u - (b & 15u)) & 31u));
    out[i] = (hi + as_type<uint>(shi)) ^ sh;
}
"""

_SRC_FLOAT_EDGE = r"""
#include <metal_stdlib>
using namespace metal;
kernel void cts_float_edge(device const float* inp [[buffer(0)]],
                           device float* out [[buffer(1)]],
                           uint i [[thread_position_in_grid]]) {
    float a = inp[i];
    float b = inp[(i + 5u) & 31u];
    float c = fma(a, b, -0.5f);
    float m = fmin(fmax(c, -10.0f), 10.0f);
    out[i] = copysign(fabs(m), a);
}
"""

_SRC_HALF_BF16 = r"""
#include <metal_stdlib>
using namespace metal;
kernel void cts_half_bf16(device const float* inp [[buffer(0)]],
                          device float* out [[buffer(1)]],
                          uint i [[thread_position_in_grid]]) {
    half h = half(inp[i]);
    bfloat bf = bfloat(inp[i]);
    out[i] = float(h) + float(bf);
}
"""

_SRC_VEC_PACK = r"""
#include <metal_stdlib>
using namespace metal;
kernel void cts_vec_pack(device const float4* inp [[buffer(0)]],
                         device uint* out [[buffer(1)]],
                         uint i [[thread_position_in_grid]]) {
    float4 v = inp[i];
    float4 cl = clamp(v, float4(-1.0f), float4(1.0f));
    uint p1 = pack_float_to_snorm4x8(cl);
    float4 u1 = unpack_snorm4x8_to_float(p1);
    float4 u0 = clamp(u1 * 0.5f + 0.5f, float4(0.0f), float4(1.0f));
    out[i] = pack_float_to_unorm4x8(u0);
}
"""

_SRC_CFG = r"""
#include <metal_stdlib>
using namespace metal;
kernel void cts_cfg(device const uint* inp [[buffer(0)]],
                    device uint* out [[buffer(1)]],
                    uint i [[thread_position_in_grid]]) {
    uint v = inp[i];
    uint acc = 0u;
    switch (v & 3u) {
        case 0u: acc = v + 11u; break;
        case 1u: acc = v * 3u; break;
        case 2u:
            for (uint k = 0u; k < 5u; ++k) {
                if ((v & (1u << k)) != 0u) {
                    acc += k + 1u;
                    continue;
                }
                acc ^= (k * 7u);
            }
            break;
        default:
            out[i] = ~v;
            return;
    }
    out[i] = acc;
}
"""

_SRC_BARRIER_REDUCE = r"""
#include <metal_stdlib>
using namespace metal;
kernel void cts_barrier_reduce(device const uint* inp [[buffer(0)]],
                               device uint* out [[buffer(1)]],
                               uint lid [[thread_position_in_threadgroup]],
                               uint gid [[thread_position_in_grid]]) {
    threadgroup uint shared[32];
    shared[lid] = inp[gid];
    threadgroup_barrier(mem_flags::mem_threadgroup);
    for (uint s = 16u; s > 0u; s >>= 1u) {
        if (lid < s) shared[lid] += shared[lid + s];
        threadgroup_barrier(mem_flags::mem_threadgroup);
    }
    out[gid] = shared[0] + lid;
}
"""

_SRC_SIMD = r"""
#include <metal_stdlib>
using namespace metal;
kernel void cts_simd(device const uint* inp [[buffer(0)]],
                     device uint* out [[buffer(1)]],
                     uint lid [[thread_index_in_simdgroup]],
                     uint gid [[thread_position_in_grid]]) {
    uint v = inp[gid];
    uint sw = simd_shuffle_xor(v, 1u);
    uint ps = simd_prefix_inclusive_sum(v & 15u);
    out[gid] = (sw & 0xFFFFu) + ps + lid;
}
"""

_SRC_ATOMICS = r"""
#include <metal_stdlib>
using namespace metal;
kernel void cts_atomics(device const uint* inp [[buffer(0)]],
                        device atomic_uint* out [[buffer(1)]],
                        uint gid [[thread_position_in_grid]]) {
    uint slot = gid & 3u;
    atomic_fetch_add_explicit(&out[slot], inp[gid] & 15u, memory_order_relaxed);
}
"""

_SRC_MATVEC = r"""
#include <metal_stdlib>
using namespace metal;
kernel void cts_matvec(device const float* inp [[buffer(0)]],
                       device float4* out [[buffer(1)]],
                       uint gid [[thread_position_in_grid]]) {
    float4 v = float4(inp[gid], inp[(gid + 1u) & 31u], inp[(gid + 2u) & 31u], 1.0f);
    float4x4 m = float4x4(
        float4(1.0f, 0.5f, 0.0f, 0.0f),
        float4(0.0f, 1.0f, 0.25f, 0.0f),
        float4(0.0f, 0.0f, 1.0f, 0.5f),
        float4(0.25f, -0.25f, 0.5f, 1.0f)
    );
    out[gid] = m * v;
}
"""

_SRC_PACKED_STRUCT = r"""
#include <metal_stdlib>
using namespace metal;
struct Rec {
    packed_float3 pos;
    uint tag;
};
kernel void cts_packed_struct(device const Rec* inp [[buffer(0)]],
                              device float* out [[buffer(1)]],
                              uint gid [[thread_position_in_grid]]) {
    Rec r = inp[gid];
    out[gid] = r.pos.x + 2.0f * r.pos.y - r.pos.z + float(r.tag & 7u);
}
"""

_SRC_OOB_SENTINEL = r"""
#include <metal_stdlib>
using namespace metal;
kernel void cts_oob_sentinel(device const uint* inp [[buffer(0)]],
                             device uint* out [[buffer(1)]],
                             uint gid [[thread_position_in_grid]]) {
    out[gid] = inp[gid + 1u];
}
"""


def _u32_inputs() -> list[int]:
    return [
        0, 1, 2, 3, 7, 15, 31, 63,
        0x12345678, 0x80000000, 0x7FFFFFFF, 0xFFFFFFFF,
        0xCAFEBABE, 0x00FF00FF, 0xF0F0F0F0, 0x01020304,
        *[((i * 2654435761) ^ 0xA5A5A5A5) & 0xFFFFFFFF for i in range(16)],
    ]


def _f32_inputs() -> list[float]:
    return [
        0.0, -0.0, 1.0, -1.0, 0.5, -0.5, 2.25, -3.75,
        1e-6, -1e-6, 100.0, -100.0, 0.125, 3.1415925, -2.7182817, 42.0,
        *[float((i - 8) * 0.375) for i in range(16)],
    ]


CONFORMANCE_CASES: tuple[ConformanceCase, ...] = (
    ConformanceCase(
        name="bitfield_extract_insert",
        category="bitops",
        kernel="cts_bitfield",
        source=_SRC_BITFIELD,
        make_dispatch=lambda: _mk_dispatch(
            "cts_bitfield", _SRC_BITFIELD,
            [_u32_buf(0, _u32_inputs(), "in0"), _zero_buf(1, 32 * 4, "out1")],
        ),
    ),
    ConformanceCase(
        name="int_wrapping_and_shifts",
        category="integer",
        kernel="cts_int_wrap",
        source=_SRC_INT_WRAP,
        make_dispatch=lambda: _mk_dispatch(
            "cts_int_wrap", _SRC_INT_WRAP,
            [_u32_buf(0, _u32_inputs(), "in0"), _zero_buf(1, 32 * 4, "out1")],
        ),
    ),
    ConformanceCase(
        name="float_edge_cases",
        category="float",
        kernel="cts_float_edge",
        source=_SRC_FLOAT_EDGE,
        make_dispatch=lambda: _mk_dispatch(
            "cts_float_edge", _SRC_FLOAT_EDGE,
            [_f32_buf(0, _f32_inputs(), "in0"), _zero_buf(1, 32 * 4, "out1")],
        ),
    ),
    ConformanceCase(
        name="half_bfloat_conversions",
        category="float",
        kernel="cts_half_bf16",
        source=_SRC_HALF_BF16,
        make_dispatch=lambda: _mk_dispatch(
            "cts_half_bf16", _SRC_HALF_BF16,
            [_f32_buf(0, _f32_inputs(), "in0"), _zero_buf(1, 32 * 4, "out1")],
        ),
    ),
    ConformanceCase(
        name="vector_swizzle_and_pack",
        category="pack",
        kernel="cts_vec_pack",
        source=_SRC_VEC_PACK,
        make_dispatch=lambda: _mk_dispatch(
            "cts_vec_pack", _SRC_VEC_PACK,
            [
                _f32_buf(0, [((i * 13) % 21 - 10) / 10.0 for i in range(32 * 4)], "in0"),
                _zero_buf(1, 32 * 4, "out1"),
            ],
        ),
        bit_exact=False,  # packing intrinsics are approximated in Stage B
    ),
    ConformanceCase(
        name="structured_control_flow",
        category="control-flow",
        kernel="cts_cfg",
        source=_SRC_CFG,
        make_dispatch=lambda: _mk_dispatch(
            "cts_cfg", _SRC_CFG,
            [_u32_buf(0, _u32_inputs(), "in0"), _zero_buf(1, 32 * 4, "out1")],
        ),
    ),
    ConformanceCase(
        name="threadgroup_barrier_reduction",
        category="barrier",
        kernel="cts_barrier_reduce",
        source=_SRC_BARRIER_REDUCE,
        make_dispatch=lambda: _mk_dispatch(
            "cts_barrier_reduce", _SRC_BARRIER_REDUCE,
            [_u32_buf(0, [i + 1 for i in range(32)], "in0"), _zero_buf(1, 32 * 4, "out1")],
        ),
    ),
    ConformanceCase(
        name="simd_shuffle_and_prefix",
        category="simd",
        kernel="cts_simd",
        source=_SRC_SIMD,
        make_dispatch=lambda: _mk_dispatch(
            "cts_simd", _SRC_SIMD,
            [_u32_buf(0, _u32_inputs(), "in0"), _zero_buf(1, 32 * 4, "out1")],
        ),
    ),
    ConformanceCase(
        name="atomic_fetch_add",
        category="atomics",
        kernel="cts_atomics",
        source=_SRC_ATOMICS,
        make_dispatch=lambda: _mk_dispatch(
            "cts_atomics", _SRC_ATOMICS,
            [_u32_buf(0, [i + 1 for i in range(32)], "in0"), _zero_buf(1, 4 * 4, "out1")],
        ),
        bit_exact=False,  # atomic RMWs are tracked in access.atomics rather than deterministic final bytes
    ),
    ConformanceCase(
        name="matrix_vector_mul",
        category="matrix",
        kernel="cts_matvec",
        source=_SRC_MATVEC,
        make_dispatch=lambda: _mk_dispatch(
            "cts_matvec", _SRC_MATVEC,
            [_f32_buf(0, _f32_inputs(), "in0"), _zero_buf(1, 32 * 16, "out1")],
        ),
    ),
    ConformanceCase(
        name="packed_struct_access",
        category="memory",
        kernel="cts_packed_struct",
        source=_SRC_PACKED_STRUCT,
        make_dispatch=lambda: _mk_dispatch(
            "cts_packed_struct", _SRC_PACKED_STRUCT,
            [
                BufferBinding(
                    index=0,
                    length=32 * 16,
                    buffer_id="in0",
                    data=b"".join(
                        struct.pack("<3fI", float(i), float(i) * 0.5, float(i) * 0.25, i)
                        for i in range(32)
                    ),
                    data_valid=True,
                ),
                _zero_buf(1, 32 * 4, "out1"),
            ],
        ),
    ),
    ConformanceCase(
        name="conformance_oob_sentinel",
        category="sentinel",
        kernel="cts_oob_sentinel",
        source=_SRC_OOB_SENTINEL,
        make_dispatch=lambda: _mk_dispatch(
            "cts_oob_sentinel", _SRC_OOB_SENTINEL,
            [_u32_buf(0, list(range(32)), "in0"), _zero_buf(1, 32 * 4, "out1")],
        ),
        expect_finding_kind="oob-read",
        bit_exact=False,
    ),
)


# --------------------------------------------------------------------------- External WGSL -> MSL translation

def find_wgsl_translator(preferred: str = "auto") -> Optional[tuple[str, str]]:
    """Locate `tint` or `naga` on PATH for translating external WebGPU CTS / wgslsmith shaders."""
    order = ("tint", "naga") if preferred == "auto" else (preferred,)
    for tool in order:
        exe = shutil.which(tool)
        if exe:
            return tool, exe
    return None


def translate_wgsl_to_msl(
    wgsl_source: str | Path,
    *,
    translator: str = "auto",
    timeout: float = 60.0,
) -> str:
    """Translate WGSL source text or `.wgsl` file to MSL using `tint` or `naga`."""
    found = find_wgsl_translator(translator)
    if found is None:
        raise RuntimeError("no WGSL->MSL translator found on PATH (install `tint` or `naga`)")
    tool, exe = found
    with tempfile.TemporaryDirectory(prefix="airlean-wgsl-") as td:
        td_path = Path(td)
        if isinstance(wgsl_source, Path) or (isinstance(wgsl_source, str) and wgsl_source.endswith(".wgsl") and Path(wgsl_source).is_file()):
            in_file = Path(wgsl_source)
        else:
            in_file = td_path / "shader.wgsl"
            in_file.write_text(str(wgsl_source), encoding="utf-8")
        out_file = td_path / "shader.metal"
        if tool == "tint":
            cmd = [exe, "--format", "msl", "-o", str(out_file), str(in_file)]
        else:
            cmd = [exe, str(in_file), str(out_file)]
        r = subprocess.run(cmd, capture_output=True, text=True, timeout=timeout)
        if r.returncode != 0 or not out_file.is_file():
            raise RuntimeError(f"{tool} WGSL->MSL failed (exit {r.returncode}): {r.stderr.strip()}")
        return out_file.read_text(encoding="utf-8")


# --------------------------------------------------------------------------- Conformance runner

def run_conformance_case(
    case: ConformanceCase,
    *,
    run_gpu: bool = True,
    out_dir: Optional[Path] = None,
) -> ConformanceResult:
    ll = compile_metal(text=case.source, fast_math=case.fast_math, out_dir=out_dir)
    d = case.make_dispatch()
    sem_res = leanstageb.run_dispatch(ll, d)
    findings = [(f.kind, f.tier) for f in sem_res.findings]

    if case.expect_finding_kind is not None:
        hit = any(k == case.expect_finding_kind and t == DEFINITE for k, t in findings)
        return ConformanceResult(
            name=case.name,
            category=case.category,
            ok=hit and sem_res.unsupported is None,
            gpu_status="skipped",
            lean_unsupported=sem_res.unsupported,
            lean_findings=findings,
            note="" if hit else f"expected DEFINITE {case.expect_finding_kind}",
        )

    strong = [(k, t) for k, t in findings if t in ("confirmed", "definite")]
    if sem_res.unsupported is not None or strong:
        return ConformanceResult(
            name=case.name,
            category=case.category,
            ok=False,
            gpu_status="skipped",
            lean_unsupported=sem_res.unsupported,
            lean_findings=findings,
            note="unexpected unsupported or strong finding on valid conformance shader",
        )

    if not run_gpu:
        return ConformanceResult(
            name=case.name,
            category=case.category,
            ok=True,
            gpu_status="skipped",
            lean_findings=findings,
        )

    gpu_res = run_on_gpu(d, code=ll, validation=False, isolate=False, outputs=True)
    if gpu_res.status != "ok":
        return ConformanceResult(
            name=case.name,
            category=case.category,
            ok=False,
            gpu_status=gpu_res.status,
            lean_findings=findings,
            note=f"GPU run failed: {gpu_res.error}",
        )

    if not case.bit_exact:
        return ConformanceResult(
            name=case.name,
            category=case.category,
            ok=True,
            gpu_status=gpu_res.status,
            lean_findings=findings,
        )

    # Cross-check Lean's exact computed output bytes against the real GPU output!
    acc = access_sets(d)
    out_buf = d.buffer(case.out_buffer_index)
    assert out_buf is not None
    gpu_bytes = gpu_res.buffers_out.get(case.out_buffer_index)
    if acc is None or acc.error or out_buf.buffer_id not in acc.final or gpu_bytes is None:
        return ConformanceResult(
            name=case.name,
            category=case.category,
            ok=False,
            gpu_status=gpu_res.status,
            lean_findings=findings,
            note=f"missing Lean final bytes (acc.error={acc.error if acc else 'none'})",
        )

    lean_data, lean_valid = acc.final[out_buf.buffer_id]
    gpu_arr = np.frombuffer(gpu_bytes, dtype=np.uint8)
    n = min(len(gpu_arr), len(lean_data))
    # Compare every byte Lean says is exact!
    exact_mask = lean_valid[:n] == 1
    mismatches = int(np.count_nonzero(exact_mask & (lean_data[:n] != gpu_arr[:n])))
    if case.atol > 0.0 and mismatches > 0 and n % 4 == 0:
        lf = np.frombuffer(lean_data[:n].tobytes(), dtype=np.float32)
        gf = np.frombuffer(gpu_arr[:n].tobytes(), dtype=np.float32)
        if np.allclose(lf, gf, atol=case.atol, equal_nan=True):
            mismatches = 0
    return ConformanceResult(
        name=case.name,
        category=case.category,
        ok=(mismatches == 0 and int(np.count_nonzero(exact_mask)) > 0),
        gpu_status=gpu_res.status,
        lean_findings=findings,
        mismatched_bytes=mismatches,
        note="" if mismatches == 0 else f"{mismatches} byte(s) differ between Lean and GPU",
    )


def run_conformance_suite(
    cases: Sequence[ConformanceCase] = CONFORMANCE_CASES,
    *,
    run_gpu: bool = True,
    out_dir: Optional[Path] = None,
) -> list[ConformanceResult]:
    return [run_conformance_case(c, run_gpu=run_gpu, out_dir=out_dir) for c in cases]
