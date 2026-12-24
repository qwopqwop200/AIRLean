"""Wave 5C / T1-10 tests: LARK R1-R5 kernel mutation harness (`scripts/kernel_mutants.py`)
and adversarial fuzz regimes (`airlean/fuzz/gen.py`).
"""
from __future__ import annotations

import gzip
import importlib.util
import json
from pathlib import Path
from typing import Any

import numpy as np
import pytest

from airlean.dispatch import DEFINITE, BufferBinding, Dispatch
from airlean.fuzz import gen as fuzzgen

REPO_ROOT = Path(__file__).resolve().parents[2]
CORPUS_DIR = REPO_ROOT / "tests" / "data" / "ml_kernel_corpus"
MANIFEST_PATH = CORPUS_DIR / "manifest.json"


def _load_kernel_mutants():
    script_path = REPO_ROOT / "scripts" / "kernel_mutants.py"
    spec = importlib.util.spec_from_file_location("kernel_mutants", script_path)
    assert spec is not None and spec.loader is not None
    mod = importlib.util.module_from_spec(spec)
    # Register in sys.modules before exec so Python 3.12+ dataclasses can resolve annotations.
    import sys

    sys.modules[spec.name] = mod
    spec.loader.exec_module(mod)
    return mod


KM = _load_kernel_mutants()

_SYNTH_AIR = """target datalayout = "e-p:64:64:64-i1:8:8-i8:8:8-i16:16:16-i32:32:32-i64:64:64-f32:32:32"
target triple = "air64_v29-apple-macosx27.2.0"

@tg = internal addrspace(3) global [32 x float] undef, align 4

define void @sample_k(float addrspace(1)* %out, i32 addrspace(1)* %iout, float addrspace(1)* %x, i32 %lid) {
entry:
  %ok = icmp ult i32 %lid, 16
  %sok = icmp slt i32 %lid, 16
  br i1 %ok, label %body, label %done
body:
  %px = getelementptr inbounds float, float addrspace(1)* %x, i32 %lid
  %xv = load float, float addrspace(1)* %px, align 4
  %a1 = fadd float %xv, 1.000000e+00
  %a2 = fsub float %a1, 2.000000e+00
  %m1 = fmul float %a2, 3.000000e+00
  %d1 = fdiv float %m1, 4.000000e+00
  %i1 = add i32 %lid, 2
  %i2 = sub i32 %i1, 1
  %pt = getelementptr inbounds [32 x float], [32 x float] addrspace(3)* @tg, i32 0, i32 %lid
  store float %d1, float addrspace(3)* %pt, align 4
  call void @air.wg.barrier(i32 2, i32 1, i32 1)
  %po = getelementptr inbounds float, float addrspace(1)* %out, i32 4
  store float %d1, float addrspace(1)* %po, align 4
  store float 0.0, float addrspace(1)* %po, align 4
  %pi = getelementptr inbounds i32, i32 addrspace(1)* %iout, i32 %lid
  store i32 %i2, i32 addrspace(1)* %pi, align 4
  store i32 0, i32 addrspace(1)* %pi, align 4
  br label %done
done:
  ret void
}

declare void @air.wg.barrier(i32, i32, i32)
"""


def _load_corpus_case(case_id: str) -> tuple[str, Dispatch]:
    manifest = json.loads(MANIFEST_PATH.read_text(encoding="utf-8"))
    case: dict[str, Any] = next(c for c in manifest["cases"] if c["id"] == case_id)
    dtypes = {
        "f32": np.float32,
        "f16": np.float16,
        "i32": np.int32,
        "u32": np.uint32,
        "i8": np.int8,
        "u8": np.uint8,
    }
    buffers = []
    for spec in case["buffers"]:
        dt = np.dtype(dtypes[spec["dtype"]])
        length = int(spec["length"])
        count = length // dt.itemsize
        fill = spec["fill"]
        if isinstance(fill, list):
            arr = np.asarray(fill, dtype=dt)
        elif fill == "arange":
            arr = np.arange(count, dtype=dt)
        elif fill == "ramp":
            arr = ((np.arange(count, dtype=np.float32) + 1.0) * 0.25).astype(dt)
        else:
            arr = np.full(count, fill, dtype=dt)
        buffers.append(BufferBinding(index=int(spec["index"]), length=length, data=arr.tobytes(), data_valid=True))
    tgmem = {str(k): int(v) for k, v in (case.get("tgmem") or {}).items()}
    dispatch = Dispatch(
        kernel=case["kernel"],
        dispatch_kind=case["dispatch_kind"],
        grid=tuple(int(x) for x in case["grid"]),
        threads_per_threadgroup=tuple(int(x) for x in case["threadgroup"]),
        threadgroup_memory=tgmem,
        buffers=buffers,
        origin=f"test-mutants:{case_id}",
    )
    air_text = gzip.decompress((CORPUS_DIR / case["file"]).read_bytes()).decode("utf-8")
    return air_text, dispatch


# ---------------------------------------------------------------------------
# LARK R1-R5 mutator unit tests
# ---------------------------------------------------------------------------


def test_r1_r5_mutator_generation_and_determinism():
    """All 5 LARK classes generate deterministic single-site mutations with exact transforms."""
    m1 = KM.generate_mutants(_SYNTH_AIR)
    m2 = KM.generate_mutants(_SYNTH_AIR)
    assert m1 == m2
    assert len({m.mutant_id for m in m1}) == len(m1)

    by_kind = {k: [m for m in m1 if m.kind == k] for k in KM.MUTANT_CLASSES}

    # R1: fadd <-> fsub, fmul <-> fdiv, add <-> sub (6 sites)
    assert len(by_kind["R1"]) == 6
    r1_pairs = [(m.original, m.mutated) for m in by_kind["R1"]]
    assert any("fadd" in o and "fsub" in n for o, n in r1_pairs)
    assert any("fsub" in o and "fadd" in n for o, n in r1_pairs)
    assert any("fmul" in o and "fdiv" in n for o, n in r1_pairs)
    assert any("fdiv" in o and "fmul" in n for o, n in r1_pairs)
    assert any("= add i32" in o and "= sub i32" in n for o, n in r1_pairs)
    assert any("= sub i32" in o and "= add i32" in n for o, n in r1_pairs)

    # R2: both variable GEP indices (add %idx, 1) and constant offset (4 -> 5)
    assert len(by_kind["R2"]) == 4
    assert any("add i32 %lid, 1" in m.air_text for m in by_kind["R2"])
    assert any("float addrspace(1)* %out, i32 5" in m.air_text for m in by_kind["R2"])

    # R3: barrier line removed from function body while declaration remains untouched
    assert len(by_kind["R3"]) == 1
    r3 = by_kind["R3"][0]
    assert "call void @air.wg.barrier(" not in r3.air_text
    assert "declare void @air.wg.barrier(i32, i32, i32)" in r3.air_text

    # R4: ult -> ule and slt -> sle
    assert len(by_kind["R4"]) == 2
    assert any("icmp ule i32 %lid, 16" in m.air_text for m in by_kind["R4"])
    assert any("icmp sle i32 %lid, 16" in m.air_text for m in by_kind["R4"])

    # R5: store float %v -> 0.0, store i32 %v -> 0, skipping already-zero stores
    assert len(by_kind["R5"]) == 3
    assert any("store float 0.0, float addrspace(1)* %po, align 4" in m.mutated for m in by_kind["R5"])
    assert any("store i32 0, i32 addrspace(1)* %pi, align 4" in m.mutated for m in by_kind["R5"])
    assert not any("store float 0.0," in m.original for m in by_kind["R5"])
    assert not any("store i32 0," in m.original for m in by_kind["R5"])

    # Class filtering and validation
    only_r3 = KM.generate_mutants(_SYNTH_AIR, classes=("R3",))
    assert [m.kind for m in only_r3] == ["R3"]
    with pytest.raises(ValueError, match="unknown mutant class"):
        KM.generate_mutants(_SYNTH_AIR, classes=("R9",))


def test_r2_r3_r4_stageb_mutation_campaigns_kill_injected_bugs():
    """Stage B kills R2 (OOB), R3 (back-edge race), and R4 (boundary guard flip) mutants on clean kernels."""
    # R2: off-by-one GEP index on mlx_rmsnorm_clean triggers DEFINITE OOB in Stage B
    air_rms, disp_rms = _load_corpus_case("mlx_rmsnorm_clean")
    res_r2 = KM.run_mutation_campaign(air_rms, disp_rms, classes=("R2",))
    assert res_r2.total >= 3
    assert res_r2.killed >= 3
    assert res_r2.unsupported == 0
    assert all(
        o.status == "killed-stageb"
        and any(f["kind"] in ("oob-read", "oob-write") and f["tier"] == DEFINITE for f in o.findings)
        for o in res_r2.outcomes
    )

    # R3: removing either barrier in llm_gemm_backedge_clean triggers DEFINITE race in Stage B
    air_gemm, disp_gemm = _load_corpus_case("llm_gemm_backedge_clean")
    res_r3 = KM.run_mutation_campaign(air_gemm, disp_gemm, classes=("R3",))
    assert res_r3.total == 2
    assert res_r3.killed == 2
    assert res_r3.unsupported == 0
    assert all(
        o.status == "killed-stageb"
        and any(f["kind"] == "race" and f["tier"] == DEFINITE for f in o.findings)
        for o in res_r3.outcomes
    )

    # R4: flipping `icmp ult i32 %gid, 20` -> `icmp ule` in llm_ragged_tile_clean triggers DEFINITE OOB
    air_rag, disp_rag = _load_corpus_case("llm_ragged_tile_clean")
    res_r4 = KM.run_mutation_campaign(air_rag, disp_rag, classes=("R4",))
    assert res_r4.total == 1
    assert res_r4.killed == 1
    assert res_r4.unsupported == 0
    assert any(f["kind"] in ("oob-read", "oob-write") and f["tier"] == DEFINITE for f in res_r4.outcomes[0].findings)

    # R1 and R5 mutants on llm_ragged_tile_clean stay syntactically valid and run cleanly in Stage B
    res_r15 = KM.run_mutation_campaign(air_rag, disp_rag, classes=("R1", "R5"))
    assert res_r15.total == 2
    assert res_r15.unsupported == 0
    assert res_r15.by_class["R1"]["total"] == 1
    assert res_r15.by_class["R5"]["total"] == 1


def test_r1_and_r5_killed_by_prove_spec(tmp_path: Path):
    """R1 arithmetic flip and R5 store-value corruption are killed when paired with a functional spec."""
    from airlean.checks import prove as prove_mod

    try:
        prove_mod.require()
    except Exception:
        pytest.skip("proveCheck / CaDiCaL not available in this environment")

    ll_text = """target datalayout = "e-p:64:64:64-i1:8:8-i8:8:8-i16:16:16-i32:32:32-i64:64:64-f32:32:32"
target triple = "air64_v29-apple-macosx27.2.0"

define void @add_k(i32 addrspace(1)* %out, i32 addrspace(1)* %a, i32 addrspace(1)* %b, i32 %gid) {
entry:
  %pa = getelementptr inbounds i32, i32 addrspace(1)* %a, i32 %gid
  %pb = getelementptr inbounds i32, i32 addrspace(1)* %b, i32 %gid
  %va = load i32, i32 addrspace(1)* %pa, align 4
  %vb = load i32, i32 addrspace(1)* %pb, align 4
  %sum = add i32 %va, %vb
  %po = getelementptr inbounds i32, i32 addrspace(1)* %out, i32 %gid
  store i32 %sum, i32 addrspace(1)* %po, align 4
  ret void
}

!air.kernel = !{!0}
!0 = !{void (i32 addrspace(1)*, i32 addrspace(1)*, i32 addrspace(1)*, i32)* @add_k, !1, !2}
!1 = !{}
!2 = !{!3, !4, !5, !6}
!3 = !{i32 0, !"air.buffer", !"air.location_index", i32 0, i32 1, !"air.read_write", !"air.address_space", i32 1, !"air.arg_type_size", i32 4, !"air.arg_type_align_size", i32 4, !"air.arg_type_name", !"int", !"air.arg_name", !"out"}
!4 = !{i32 1, !"air.buffer", !"air.location_index", i32 1, i32 1, !"air.read", !"air.address_space", i32 1, !"air.arg_type_size", i32 4, !"air.arg_type_align_size", i32 4, !"air.arg_type_name", !"int", !"air.arg_name", !"a"}
!5 = !{i32 2, !"air.buffer", !"air.location_index", i32 2, i32 1, !"air.read", !"air.address_space", i32 1, !"air.arg_type_size", i32 4, !"air.arg_type_align_size", i32 4, !"air.arg_type_name", !"int", !"air.arg_name", !"b"}
!6 = !{i32 3, !"air.thread_position_in_grid", !"air.arg_type_name", !"uint", !"air.arg_name", !"gid"}
"""
    spec_path = tmp_path / "add_k.spec"
    spec_path.write_text(
        "kernel add_k\n"
        "grid 4\n"
        "threadgroup 4\n"
        "buffer 0 out u32[4]\n"
        "buffer 1 a u32[4]\n"
        "buffer 2 b u32[4]\n"
        "ensure for i in 0..4: out[i] == a[i] + b[i]\n",
        encoding="utf-8",
    )

    res = KM.run_mutation_campaign(
        ll_text,
        dispatch=None,
        classes=("R1", "R5"),
        spec_path=spec_path,
        use_stageb=False,
        use_prove=True,
        prove_timeout=15,
        prove_samples=8,
    )
    assert res.total == 2
    assert res.killed == 2
    assert all(o.status == "killed-prove" and o.prove_status == "refuted" for o in res.outcomes)


# ---------------------------------------------------------------------------
# Adversarial fuzz regime helpers in `airlean/fuzz/gen.py`
# ---------------------------------------------------------------------------


@pytest.mark.parametrize("dtype", [np.float16, np.float32, np.float64])
@pytest.mark.parametrize("shape", [(64,), (4, 64), (2, 3, 128), (1,)])
def test_gen_prefix_masked_regime(dtype, shape):
    """Contiguous leading `-inf` prefix blocks with finite suffixes and zero NaNs."""
    rng1 = np.random.default_rng(42)
    rng2 = np.random.default_rng(42)
    arr = fuzzgen.gen_prefix_masked(rng1, shape, dtype=dtype)
    arr2 = fuzzgen.gen_prefix_masked(rng2, shape, dtype=dtype)
    assert arr.shape == shape
    assert arr.dtype == np.dtype(dtype)
    assert np.array_equal(arr, arr2)
    assert not np.any(np.isnan(arr))
    assert not np.any(np.isposinf(arr))

    rows = arr.reshape(-1, shape[-1])
    for row in rows:
        is_ninf = np.isneginf(row)
        assert bool(is_ninf[0]), "each row must begin with -inf"
        # Prefix must be contiguous: no -inf after the first finite entry.
        finite_idx = np.flatnonzero(np.isfinite(row))
        if finite_idx.size > 0:
            first_fin = int(finite_idx[0])
            assert np.all(is_ninf[:first_fin])
            assert np.all(np.isfinite(row[first_fin:]))
    if shape[-1] >= 2:
        assert np.any(np.isfinite(arr))


def test_gen_prefix_masked_edge_shapes_and_validation():
    rng = np.random.default_rng(7)
    empty = fuzzgen.gen_prefix_masked(rng, (3, 0), dtype=np.float32)
    assert empty.shape == (3, 0) and empty.dtype == np.float32
    scalar = fuzzgen.gen_prefix_masked(rng, (), dtype=np.float32)
    assert scalar.shape == () and bool(np.isneginf(scalar))
    with pytest.raises(ValueError, match="floating dtype"):
        fuzzgen.gen_prefix_masked(rng, (8,), dtype=np.int32)


@pytest.mark.parametrize("dtype", [np.float16, np.float32, np.float64])
@pytest.mark.parametrize("shape", [(16,), (4, 32), (2, 2, 64)])
def test_gen_steep_log_decay_regime(dtype, shape):
    """Steep/bimodal log-decay sequences are finite, <= 0, and have dynamic-range span > 80."""
    for seed in (0, 1, 99):
        arr = fuzzgen.gen_steep_log_decay(np.random.default_rng(seed), shape, dtype=dtype)
        assert arr.shape == shape
        assert arr.dtype == np.dtype(dtype)
        assert np.all(np.isfinite(arr))
        assert np.all(arr <= 0.0)
        span = float(np.max(arr.astype(np.float64)) - np.min(arr.astype(np.float64)))
        assert span > 80.0, f"expected dynamic-range span > 80, got {span}"


def test_gen_steep_log_decay_edge_shapes_and_validation():
    rng = np.random.default_rng(11)
    assert fuzzgen.gen_steep_log_decay(rng, (0, 8)).shape == (0, 8)
    s0 = fuzzgen.gen_steep_log_decay(rng, ())
    assert s0.shape == () and float(s0) <= 0.0
    with pytest.raises(ValueError, match="floating dtype"):
        fuzzgen.gen_steep_log_decay(rng, (8,), dtype=np.uint8)


def test_gen_raw_e8m0_edge_regime():
    """E8M0 edge bytes are uint8 and concentrated in [103..115], [139..151], and {0, 255}."""
    allowed = set(range(103, 116)) | set(range(139, 152)) | {0, 255}
    for count in (0, 1, 3, 4, 32, 256):
        out = fuzzgen.gen_raw_e8m0_edge(np.random.default_rng(123 + count), count)
        assert out.shape == (count,)
        assert out.dtype == np.uint8
        vals = set(int(x) for x in out.tolist())
        assert vals <= allowed
        if count >= 4:
            assert 0 in vals
            assert 255 in vals
            assert vals & set(range(103, 116))
            assert vals & set(range(139, 152))

    with pytest.raises(ValueError, match="non-negative"):
        fuzzgen.gen_raw_e8m0_edge(np.random.default_rng(0), -1)


@pytest.mark.parametrize("block_size", [64, 256, 512, 1024])
def test_gen_inner_stride0_2p31_meta_regime(block_size):
    """Stride-0 2^31 boundary descriptor hits signed 32-bit wraparound with O(1) physical storage."""
    meta = fuzzgen.gen_inner_stride0_2p31_meta(block_size=block_size)
    assert meta["regime"] == "inner_stride0_2p31"
    assert meta["block_size"] == block_size
    assert meta["inner_stride"] == 0
    assert meta["strides"][-1] == 0
    assert meta["physical_elems"] == 1
    assert meta["wrap_start"] == (1 << 31) - block_size
    assert meta["logical_inner"] == (1 << 31) - 1
    assert meta["logical_shape"] == (1, (1 << 31) - 1)
    assert meta["wrap_start"] + block_size == (1 << 31)
    assert meta["view_ops"] == [("broadcast", [1, (1 << 31) - 1])]


def test_gen_inner_stride0_2p31_meta_validation():
    assert fuzzgen.gen_inner_stride0_2p31_meta()["block_size"] == 256
    with pytest.raises(ValueError, match="block_size"):
        fuzzgen.gen_inner_stride0_2p31_meta(0)
    with pytest.raises(ValueError, match="block_size"):
        fuzzgen.gen_inner_stride0_2p31_meta(1 << 31)
