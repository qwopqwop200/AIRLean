"""Buggy/fixed and boundary-straddling tests for spec-ULP interval evaluation of
approximate Metal math functions (atan2, fast_pow, fast_log, log2, fast_log2).

DEFINITE is permitted ONLY when every float in the MSL §7.4 ULP interval produces the exact
same comparison or integer conversion; any boundary-straddling interval stays SUSPECT.
"""
from __future__ import annotations

import struct

import pytest

from airlean.analyze import Options, run_pipeline
from airlean.dispatch import DEFINITE, SUSPECT, BufferBinding, Dispatch

pytestmark = [pytest.mark.lean, pytest.mark.toolchain]

H = "#include <metal_stdlib>\nusing namespace metal;\n"


def _run(tmp_path, name: str, src: str, a_vals: list[float], b_vals: list[float] | None = None):
    n = len(a_vals)
    bufs = [
        BufferBinding(0, n * 4, buffer_id="0xa", alloc_length=n * 4, data=bytes(n * 4), data_valid=True),
        BufferBinding(1, n * 4, buffer_id="0xb", alloc_length=n * 4,
                      data=struct.pack(f"<{n}f", *a_vals), data_valid=True),
    ]
    if b_vals is not None:
        bufs.append(BufferBinding(2, n * 4, buffer_id="0xc", alloc_length=n * 4,
                                  data=struct.pack(f"<{n}f", *b_vals), data_valid=True))
    d = Dispatch(
        kernel=name,
        library_kind="source",
        source=src,
        compile_options={"fastMathEnabled": False},
        dispatch_kind="threads",
        grid=(n, 1, 1),
        threads_per_threadgroup=(n, 1, 1),
        pid=1,
        seq=0,
        buffers=bufs,
    )
    rec = tmp_path / f"{name}.jsonl"
    rec.write_text(d.to_json() + "\n", encoding="utf-8")
    return run_pipeline([d], rec, Options(gpu=False, hazard=False, workers=1))


def test_atan2_interval_definite_vs_boundary_and_fixed(tmp_path):
    """atan2(1.0, 1.0) ≈ 0.7854 is strictly > 0.5 across its entire ULP interval -> DEFINITE;
    comparing against its center value 0.7853982f straddles the interval -> SUSPECT; fixed twin -> clean."""
    buggy = H + """
kernel void atan2_bug(device int* out [[buffer(0)]], device const float* y [[buffer(1)]],
                      device const float* x [[buffer(2)]], uint i [[thread_position_in_grid]]) {
    float ang = atan2(y[i], x[i]);
    if (ang > 0.5f) {
        out[i + 32u] = 1;
    }
}
"""
    boundary = H + """
kernel void atan2_bnd(device int* out [[buffer(0)]], device const float* y [[buffer(1)]],
                      device const float* x [[buffer(2)]], uint i [[thread_position_in_grid]]) {
    float ang = atan2(y[i], x[i]);
    if (ang > 0.7853981f) {
        out[i + 32u] = 1;
    }
}
"""
    fixed = H + """
kernel void atan2_fix(device int* out [[buffer(0)]], device const float* y [[buffer(1)]],
                      device const float* x [[buffer(2)]], uint i [[thread_position_in_grid]]) {
    float ang = atan2(y[i], x[i]);
    if (ang > 0.5f) {
        out[i] = 1;
    }
}
"""
    res_bug = _run(tmp_path, "atan2_bug", buggy, [1.0] * 32, [1.0] * 32)
    oobs = [f for f in res_bug.findings if f.kind == "oob-write" and f.tier == DEFINITE]
    assert oobs, res_bug.findings
    assert all(str(f.details.get("lean", "")).startswith("verified:") for f in oobs)

    res_bnd = _run(tmp_path, "atan2_bnd", boundary, [1.0] * 32, [1.0] * 32)
    assert not [f for f in res_bnd.findings if f.tier == DEFINITE], res_bnd.findings
    assert any(f.tier == SUSPECT for f in res_bnd.findings), res_bnd.findings

    res_fix = _run(tmp_path, "atan2_fix", fixed, [1.0] * 32, [1.0] * 32)
    assert not [f for f in res_fix.findings if f.tier == DEFINITE], res_fix.findings


def test_fast_log_and_log2_truncation_definite_vs_integer_boundary(tmp_path):
    """precise::log2(20.0f) ≈ 4.3219 and precise::log(12.0f) ≈ 2.4849 truncate cleanly across
    their ULP interval -> DEFINITE OOB; precise::log2(16.0f) == 4.0 straddles 4.0 -> SUSPECT;
    fast::log2/fast::log stay SUSPECT across generations (M1/M2 deviate by 55k–6.48M ULP)."""
    src_log2 = H + """
kernel void log2_idx(device int* out [[buffer(0)]], device const float* a [[buffer(1)]],
                     uint i [[thread_position_in_grid]]) {
    int idx = int(precise::log2(a[i])) + 32;
    out[idx] = 1;
}
"""
    src_plog = H + """
kernel void plog_idx(device int* out [[buffer(0)]], device const float* a [[buffer(1)]],
                     uint i [[thread_position_in_grid]]) {
    int idx = int(precise::log(a[i])) + 32;
    out[idx] = 1;
}
"""
    src_flog = H + """
kernel void flog_idx(device int* out [[buffer(0)]], device const float* a [[buffer(1)]],
                     uint i [[thread_position_in_grid]]) {
    int idx = int(fast::log(a[i])) + 32;
    out[idx] = 1;
}
"""
    # Interior of (4, 5): entire precise::log2 ULP interval truncates to 4 -> DEFINITE
    res_ok = _run(tmp_path, "log2_idx", src_log2, [20.0] * 32)
    oobs = [f for f in res_ok.findings if f.kind == "oob-write" and f.tier == DEFINITE]
    assert oobs, res_ok.findings
    assert all(str(f.details.get("lean", "")).startswith("verified:") for f in oobs)

    # Exact power of 2: 16.0f -> log2 = 4.0f -> ±ULP straddles 4.0 -> MUST stay SUSPECT (never DEFINITE)
    res_straddle = _run(tmp_path, "log2_idx", src_log2, [16.0] * 32)
    assert not [f for f in res_straddle.findings if f.tier == DEFINITE], res_straddle.findings
    assert any(f.tier == SUSPECT for f in res_straddle.findings), res_straddle.findings

    # precise::log(12.0f) ≈ 2.4849 -> entire ULP interval truncates to 2 -> DEFINITE
    res_plog = _run(tmp_path, "plog_idx", src_plog, [12.0] * 32)
    oobs_pl = [f for f in res_plog.findings if f.kind == "oob-write" and f.tier == DEFINITE]
    assert oobs_pl, res_plog.findings
    assert all(str(f.details.get("lean", "")).startswith("verified:") for f in oobs_pl)

    # fast::log(12.0f) -> unbounded on Apple7/Apple8 (M1/M2) -> MUST stay SUSPECT
    res_flog = _run(tmp_path, "flog_idx", src_flog, [12.0] * 32)
    assert not [f for f in res_flog.findings if f.tier == DEFINITE], res_flog.findings
    assert any(f.tier == SUSPECT for f in res_flog.findings), res_flog.findings


def test_fast_pow_affine_chain_definite_vs_boundary(tmp_path):
    """fast::pow(2.0f, 2.5f) * 2.0f + 1.0f ≈ 12.3137 propagates through affine interval arithmetic
    and collapses at int(...) -> DEFINITE; straddling threshold stays SUSPECT."""
    src_bug = H + """
kernel void fpow_bug(device int* out [[buffer(0)]], device const float* a [[buffer(1)]],
                     device const float* b [[buffer(2)]], uint i [[thread_position_in_grid]]) {
    float v = fast::pow(a[i], b[i]) * 2.0f + 1.0f;
    int idx = int(v) + 32;
    out[idx] = 1;
}
"""
    src_bnd = H + """
kernel void fpow_bnd(device int* out [[buffer(0)]], device const float* a [[buffer(1)]],
                     device const float* b [[buffer(2)]], uint i [[thread_position_in_grid]]) {
    float v = fast::pow(a[i], b[i]);
    if (v >= 8.0f) {
        out[i + 32u] = 1;
    }
}
"""
    res_bug = _run(tmp_path, "fpow_bug", src_bug, [2.0] * 32, [2.5] * 32)
    oobs = [f for f in res_bug.findings if f.kind == "oob-write" and f.tier == DEFINITE]
    assert oobs, res_bug.findings
    assert all(str(f.details.get("lean", "")).startswith("verified:") for f in oobs)

    # fast::pow(2.0f, 3.0f) ≈ 8.0 ± 34 ULP straddles 8.0 -> MUST NOT be DEFINITE
    res_bnd = _run(tmp_path, "fpow_bnd", src_bnd, [2.0] * 32, [3.0] * 32)
    assert not [f for f in res_bnd.findings if f.tier == DEFINITE], res_bnd.findings
    assert any(f.tier == SUSPECT for f in res_bnd.findings), res_bnd.findings
