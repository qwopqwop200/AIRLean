"""PR-13 prove-mode tests: symbolic read/write frames (V37), simdgroup_matrix_8x8 (V40a),
and relational kernel equivalence `airlean prove --equiv` (V40b).
"""
from __future__ import annotations

import json
from pathlib import Path

import pytest

from airlean.checks import prove
from airlean.cli import main as cli_main

pytestmark = [pytest.mark.lean, pytest.mark.toolchain]


@pytest.fixture(scope="module", autouse=True)
def built():
    prove.require()


def _write(tmp_path: Path, name: str, text: str) -> Path:
    p = tmp_path / name
    p.write_text(text)
    return p


# ---------------------------------------------------------------------------
# V37: Intra-threadgroup symbolic-offset read/write disjointness (rcond)
# ---------------------------------------------------------------------------

INTRA_FRAME_SRC = """
#include <metal_stdlib>
using namespace metal;

kernel void disjoint_same_buf(
    device uint* buf [[buffer(0)]],
    device const uint* idx [[buffer(1)]],
    uint gid [[thread_position_in_grid]]) {
  uint r = idx[gid];
  uint v = buf[r];
  buf[4u + gid] = v + 1u;
}

kernel void colliding_same_buf(
    device uint* buf [[buffer(0)]],
    device const uint* idx [[buffer(1)]],
    uint gid [[thread_position_in_grid]]) {
  uint r = idx[gid];
  uint v = buf[r];
  buf[gid] = v + 1u;
}
"""


def test_v37_intra_tg_symbolic_read_disjoint_proved(tmp_path):
    src = _write(tmp_path, "intra.metal", INTRA_FRAME_SRC)
    spec = (
        prove.SpecBuilder("disjoint_same_buf")
        .grid(4)
        .threadgroup(4)
        .buf("buf", 0, "u32", 8)
        .buf("idx", 1, "u32", 4)
        .require("for i in 0..4: idx[i] < 4")
        .ensure("for i in 0..4: buf[4 + i] == old(buf[idx[i]]) + 1")
    )
    r = spec.prove(src)
    assert r["status"] == "proved", r


def test_v37_intra_tg_symbolic_read_colliding_not_proved(tmp_path):
    src = _write(tmp_path, "intra_race.metal", INTRA_FRAME_SRC)
    spec = (
        prove.SpecBuilder("colliding_same_buf")
        .grid(4)
        .threadgroup(4)
        .buf("buf", 0, "u32", 4)
        .buf("idx", 1, "u32", 4)
        .require("for i in 0..4: idx[i] < 4")
        .ensure("for i in 0..4: buf[i] == old(buf[idx[i]]) + 1")
    )
    r = spec.prove(src)
    assert r["status"] != "proved", r


# ---------------------------------------------------------------------------
# V37: Cross-threadgroup symbolic-offset disjointness (crossRaceCheck)
# ---------------------------------------------------------------------------

CROSS_TG_FRAME_SRC = """
#include <metal_stdlib>
using namespace metal;

kernel void cross_tg_disjoint(
    device uint* buf [[buffer(0)]],
    device const uint* off [[buffer(1)]],
    threadgroup uint* tile [[threadgroup(0)]],
    uint gid [[thread_position_in_grid]],
    uint lid [[thread_position_in_threadgroup]],
    uint tgid [[threadgroup_position_in_grid]]) {
  uint base = tgid * 4u;
  uint idx = base + off[gid];
  tile[lid] = buf[idx];
  threadgroup_barrier(mem_flags::mem_threadgroup);
  buf[8u + base + lid] = tile[lid] + 1u;
}

kernel void cross_tg_colliding(
    device uint* buf [[buffer(0)]],
    device const uint* off [[buffer(1)]],
    threadgroup uint* tile [[threadgroup(0)]],
    uint gid [[thread_position_in_grid]],
    uint lid [[thread_position_in_threadgroup]],
    uint tgid [[threadgroup_position_in_grid]]) {
  uint idx = off[gid];
  tile[lid] = buf[idx];
  threadgroup_barrier(mem_flags::mem_threadgroup);
  buf[gid] = tile[lid] + 1u;
}
"""


def test_v37_cross_tg_symbolic_disjoint_proved(tmp_path):
    src = _write(tmp_path, "cross_tg.metal", CROSS_TG_FRAME_SRC)
    spec = (
        prove.SpecBuilder("cross_tg_disjoint")
        .grid(8)
        .threadgroup(4)
        .buf("buf", 0, "u32", 16)
        .buf("off", 1, "u32", 8)
        .tgmem(0, 16)
        .require("for i in 0..8: off[i] < 4")
        .ensure("for i in 0..4: buf[8 + i] == old(buf[off[i]]) + 1")
        .ensure("for i in 0..4: buf[12 + i] == old(buf[4 + off[4 + i]]) + 1")
    )
    r = spec.prove(src)
    assert r["status"] == "proved", r


def test_v37_cross_tg_symbolic_colliding_not_proved(tmp_path):
    src = _write(tmp_path, "cross_tg_race.metal", CROSS_TG_FRAME_SRC)
    spec = (
        prove.SpecBuilder("cross_tg_colliding")
        .grid(8)
        .threadgroup(4)
        .buf("buf", 0, "u32", 8)
        .buf("off", 1, "u32", 8)
        .tgmem(0, 16)
        .require("for i in 0..8: off[i] < 8")
        .ensure("for i in 0..8: buf[i] == old(buf[off[i]]) + 1")
    )
    r = spec.prove(src)
    assert r["status"] != "proved", r


# ---------------------------------------------------------------------------
# V40a: simdgroup_matrix_8x8 load / store / init_filled / multiply_accumulate
# ---------------------------------------------------------------------------

SIMDGROUP_MAT_SRC = """
#include <metal_stdlib>
using namespace metal;

kernel void mat_copy_f32(
    device const float* src [[buffer(0)]],
    device float* dst [[buffer(1)]]) {
  simdgroup_float8x8 m;
  simdgroup_load(m, src, 8);
  simdgroup_store(m, dst, 8);
}

kernel void mat_mma_f16(
    device const half* A [[buffer(0)]],
    device const half* B [[buffer(1)]],
    device const half* C [[buffer(2)]],
    device half* D [[buffer(3)]]) {
  simdgroup_half8x8 ma, mb, mc, md;
  simdgroup_load(ma, A, 8);
  simdgroup_load(mb, B, 8);
  simdgroup_load(mc, C, 8);
  simdgroup_multiply_accumulate(md, ma, mb, mc);
  simdgroup_store(md, D, 8);
}

kernel void mat_mma_ref_f16(
    device const half* A [[buffer(0)]],
    device const half* B [[buffer(1)]],
    device const half* C [[buffer(2)]],
    device half* D [[buffer(3)]],
    uint lid [[thread_position_in_threadgroup]]) {
  for (uint e = 0; e < 2; ++e) {
    uint idx = lid * 2u + e;
    uint row = idx / 8u;
    uint col = idx % 8u;
    half acc = C[idx];
    for (uint k = 0; k < 8; ++k) {
      acc = fma(A[row * 8u + k], B[k * 8u + col], acc);
    }
    D[idx] = acc;
  }
}

kernel void mat_mma_f32_zero_load(
    device const float* A [[buffer(0)]],
    device const float* B [[buffer(1)]],
    device const float* C [[buffer(2)]],
    device float* D [[buffer(3)]]) {
  simdgroup_float8x8 ma, mb, mc, md;
  simdgroup_load(ma, A, 8);
  simdgroup_load(mb, B, 8);
  simdgroup_load(mc, C, 8);
  simdgroup_multiply_accumulate(md, ma, mb, mc);
  simdgroup_store(md, D, 8);
}

kernel void mat_mma_f32_init_zero(
    device const float* A [[buffer(0)]],
    device const float* B [[buffer(1)]],
    device const float* C [[buffer(2)]],
    device float* D [[buffer(3)]]) {
  (void)C;
  simdgroup_float8x8 ma, mb, md;
  simdgroup_load(ma, A, 8);
  simdgroup_load(mb, B, 8);
  simdgroup_float8x8 mz(0.0f);
  simdgroup_multiply_accumulate(md, ma, mb, mz);
  simdgroup_store(md, D, 8);
}
"""


def test_v40a_simdgroup_matrix_load_store_proved(tmp_path):
    src = _write(tmp_path, "mat.metal", SIMDGROUP_MAT_SRC)
    spec = (
        prove.SpecBuilder("mat_copy_f32")
        .grid(32)
        .threadgroup(32)
        .buf("src", 0, "f32", 64)
        .buf("dst", 1, "f32", 64)
        .ensure("for i in 0..64: dst[i] == src[i]")
    )
    r = spec.prove(src)
    assert r["status"] == "proved", r


def test_v40a_simdgroup_matrix_load_store_wrong_spec_refuted(tmp_path):
    src = _write(tmp_path, "mat_bad.metal", SIMDGROUP_MAT_SRC)
    spec = (
        prove.SpecBuilder("mat_copy_f32")
        .grid(32)
        .threadgroup(32)
        .buf("src", 0, "f32", 64)
        .buf("dst", 1, "f32", 64)
        .ensure("dst[0] == src[1]")
    )
    r = spec.prove(src)
    assert r["status"] == "refuted", r
    assert r["counterexample"]["kind"] == "wrong result"


def test_v40a_v40b_simdgroup_mma_f16_equiv_to_scalar_fma_chain(tmp_path):
    src = _write(tmp_path, "mat_mma_f16.metal", SIMDGROUP_MAT_SRC)
    spec = (
        prove.SpecBuilder("mat_mma_f16")
        .grid(32)
        .threadgroup(32)
        .buf("A", 0, "f16", 64)
        .buf("B", 1, "f16", 64)
        .buf("C", 2, "f16", 64)
        .buf("D", 3, "f16", 64)
    )
    r = spec.prove_equiv(src, src, kernel2="mat_mma_ref_f16")
    assert r["status"] == "proved", r


def test_v40a_v40b_simdgroup_mma_f32_init_filled_equiv_and_refuted(tmp_path):
    src = _write(tmp_path, "mat_mma_f32.metal", SIMDGROUP_MAT_SRC)
    # When C is fixed to 0.0, init_filled(0.0f) and loading C produce bit-exact identical f32 MMA outputs.
    spec_ok = (
        prove.SpecBuilder("mat_mma_f32_zero_load")
        .grid(32)
        .threadgroup(32)
        .buf("A", 0, "f32", 64)
        .buf("B", 1, "f32", 64)
        .buf("C", 2, "f32", 64, fixed=[0.0] * 64)
        .buf("D", 3, "f32", 64)
    )
    r_ok = spec_ok.prove_equiv(src, src, kernel2="mat_mma_f32_init_zero")
    assert r_ok["status"] == "proved", r_ok

    # When C is unconstrained, ignoring C is refuted with an equiv-mismatch counterexample.
    spec_bad = (
        prove.SpecBuilder("mat_mma_f32_zero_load")
        .grid(32)
        .threadgroup(32)
        .buf("A", 0, "f32", 64)
        .buf("B", 1, "f32", 64)
        .buf("C", 2, "f32", 64)
        .buf("D", 3, "f32", 64)
    )
    r_bad = spec_bad.prove_equiv(src, src, kernel2="mat_mma_f32_init_zero")
    assert r_bad["status"] == "refuted", r_bad
    assert r_bad["counterexample"]["kind"] == "equiv-mismatch"


# ---------------------------------------------------------------------------
# V40b: Relational kernel equivalence (--equiv, --kernel2, --cert, --check-cert)
# ---------------------------------------------------------------------------

EQUIV_K1 = """
#include <metal_stdlib>
using namespace metal;

kernel void scale_add_v1(
    device const uint* a [[buffer(0)]],
    device const uint* b [[buffer(1)]],
    device uint* out [[buffer(2)]],
    uint i [[thread_position_in_grid]]) {
  out[i] = (a[i] + b[i]) * 2u;
}
"""

EQUIV_K2 = """
#include <metal_stdlib>
using namespace metal;

kernel void scale_add_v2(
    device const uint* a [[buffer(0)]],
    device const uint* b [[buffer(1)]],
    device uint* out [[buffer(2)]],
    uint i [[thread_position_in_grid]]) {
  out[i] = (a[i] << 1u) + (b[i] << 1u);
}

kernel void scale_add_buggy(
    device const uint* a [[buffer(0)]],
    device const uint* b [[buffer(1)]],
    device uint* out [[buffer(2)]],
    uint i [[thread_position_in_grid]]) {
  out[i] = (a[i] << 1u) + b[i];
}
"""


def test_v40b_equiv_proved_and_cert_roundtrip(tmp_path):
    k1 = _write(tmp_path, "k1.metal", EQUIV_K1)
    k2 = _write(tmp_path, "k2.metal", EQUIV_K2)
    spec_path = _write(
        tmp_path,
        "equiv.spec",
        "kernel scale_add_v1\ngrid 8\nthreadgroup 8\n"
        "buffer 0 a u32[8]\nbuffer 1 b u32[8]\nbuffer 2 out u32[8]\n",
    )
    cert_dir = tmp_path / "cert"
    r = prove.prove_equiv(k1, k2, spec_path, kernel2="scale_add_v2", cert=cert_dir)
    assert r["status"] == "proved", r
    assert (cert_dir / "manifest.json").is_file()

    rc = prove.prove_equiv(k1, k2, spec_path, kernel2="scale_add_v2", check_cert=cert_dir)
    assert rc["status"] == "proved", rc

    # Tampering with kernel2 provenance must be rejected by --check-cert.
    rc_bad = prove.prove_equiv(k1, k2, spec_path, kernel2="scale_add_buggy", check_cert=cert_dir)
    assert rc_bad["status"] != "proved", rc_bad


def test_v40b_equiv_cli_refuted_mismatch(tmp_path):
    k1 = _write(tmp_path, "k1.metal", EQUIV_K1)
    k2 = _write(tmp_path, "k2.metal", EQUIV_K2)
    spec_path = _write(
        tmp_path,
        "equiv.spec",
        "kernel scale_add_v1\ngrid 8\nthreadgroup 8\n"
        "buffer 0 a u32[8]\nbuffer 1 b u32[8]\nbuffer 2 out u32[8]\n",
    )
    out_json = tmp_path / "out.json"
    code = cli_main([
        "prove", str(k1), str(spec_path),
        "--equiv", str(k2),
        "--kernel2", "scale_add_buggy",
        "--json", str(out_json),
    ])
    assert code == 1
    doc = json.loads(out_json.read_text())
    assert doc["status"] == "refuted"
    assert doc["counterexample"]["kind"] == "equiv-mismatch"
    assert doc["counterexample"]["diff_buffers"]
