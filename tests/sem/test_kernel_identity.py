"""Tests for custom / JIT kernel identity check."""
from __future__ import annotations

import json
from pathlib import Path

import pytest

from airlean import analyze
from airlean.checks import kernelid
from airlean.dispatch import DEFINITE, SUSPECT, Dispatch
from airlean.engine import findings
from airlean.lean import seal

_SRC_A = "kernel void k_a(device float *x [[buffer(0)]], uint i [[thread_position_in_grid]]) { x[i] += 1.0f; }"
_SRC_B = "kernel void k_b(device float *x [[buffer(0)]], uint i [[thread_position_in_grid]]) { x[i] *= 2.0f; }"
_SRC_MLX_1 = "uint i = thread_position_in_grid.x; out[i] = inp[i] + 1.0f;"
_SRC_MLX_2 = "uint i = thread_position_in_grid.x; out[i] = inp[i] * 3.0f;"
_SRC_MLX_STALE = "uint i = thread_position_in_grid.x; out[i] = 999.0f;"


def _write_meta(rec: Path, entries: list[dict]) -> None:
    meta = Path(str(rec) + ".meta.jsonl")
    meta.write_text("\n".join(json.dumps(e) for e in entries) + "\n")


def _mk_dispatch(kernel: str, seq: int, source: str, *, pid: int = 100) -> Dispatch:
    return Dispatch(
        kernel=kernel,
        source=source,
        origin=f"rec:pid={pid} seq={seq} cb=1",
        pid=pid,
        seq=seq,
        grid=(1, 1, 1),
    )


def test_eager_buggy_vs_fixed_and_seal(tmp_path):
    """Eager compile_shader mismatch -> DEFINITE (with Lean verdict seal); matching source -> clean."""
    rec = tmp_path / "rec.jsonl"
    rec.write_text("")
    _write_meta(rec, [{
        "phase": "mark",
        "pid": 100,
        "seq": 5,
        "label": "airlean:kcall " + json.dumps({
            "api": "compile_shader",
            "name": "k_a",
            "source": _SRC_A,
            "s0": 4,
            "s1": 5,
            "lazy": False,
        }),
    }])

    # Buggy: dispatched pipeline ran _SRC_B instead of _SRC_A.
    with seal.session() as seal_log:
        buggy_ds = [_mk_dispatch("k_b", 4, _SRC_B)]
        fs_buggy = kernelid.findings(rec, buggy_ds)
        assert len(fs_buggy) == 1
        f = fs_buggy[0]
        assert f.tier == DEFINITE
        assert f.kind == "kernel-identity-mismatch"
        assert findings.tier_violation(f) is None
        seal.verify_seals(fs_buggy, seal_log)

    # Fixed: dispatched pipeline contains _SRC_A.
    fixed_ds = [_mk_dispatch("k_a", 4, _SRC_A)]
    assert kernelid.findings(rec, fixed_ds) == []

    # Real recording origin ("rec.jsonl:1") carries pid/seq on Dispatch fields, not in origin text
    real_origin_d = Dispatch(kernel="k_b", source=_SRC_B, origin="rec.jsonl:1", pid=100, seq=4, grid=(1, 1, 1))
    with seal.session() as seal_log:
        fs_real = kernelid.findings(rec, [real_origin_d])
        assert len(fs_real) == 1 and fs_real[0].tier == DEFINITE
        seal.verify_seals(fs_real, seal_log)


def test_eager_ambiguous_or_multi_dispatch_is_suspect_only(tmp_path):
    """Overlapping mark brackets or multi-dispatch calls are capped at SUSPECT (never DEFINITE)."""
    # Case 1: two dispatches inside one [s0, s1) bracket
    rec1 = tmp_path / "rec1.jsonl"
    rec1.write_text("")
    _write_meta(rec1, [{
        "phase": "mark",
        "pid": 100,
        "seq": 6,
        "label": "airlean:kcall " + json.dumps({
            "api": "compile_shader",
            "name": "k_a",
            "source": _SRC_A,
            "s0": 4,
            "s1": 6,
            "lazy": False,
        }),
    }])
    fs1 = kernelid.findings(rec1, [_mk_dispatch("k_b", 4, _SRC_B), _mk_dispatch("k_a", 5, _SRC_A)])
    assert len(fs1) == 1
    assert fs1[0].tier == SUSPECT
    assert fs1[0].details["ambiguous"] is True

    # Case 2: two overlapping eager kcall brackets
    rec2 = tmp_path / "rec2.jsonl"
    rec2.write_text("")
    _write_meta(rec2, [
        {
            "phase": "mark", "pid": 100, "seq": 5,
            "label": "airlean:kcall " + json.dumps({
                "api": "compile_shader", "name": "k_a", "source": _SRC_A, "s0": 4, "s1": 6, "lazy": False,
            }),
        },
        {
            "phase": "mark", "pid": 100, "seq": 6,
            "label": "airlean:kcall " + json.dumps({
                "api": "compile_shader", "name": "k_b", "source": _SRC_B, "s0": 5, "s1": 7, "lazy": False,
            }),
        },
    ])
    fs2 = kernelid.findings(rec2, [_mk_dispatch("k_b", 5, _SRC_B)])
    assert len(fs2) == 1
    assert fs2[0].tier == SUSPECT
    assert fs2[0].details["ambiguous"] is True


def test_lazy_eval_reordering_deferred_and_unrelated_fp_regression(tmp_path):
    """Lazy evaluation FP regression: queued/reordered/deferred MLX custom kernels and unrelated
    interleaved dispatches must produce ZERO findings; a genuinely stale source is SUSPECT only."""
    rec = tmp_path / "lazy.jsonl"
    rec.write_text("")
    _write_meta(rec, [
        {
            "phase": "mark", "pid": 200, "seq": 10,
            "label": "airlean:kcall " + json.dumps({
                "api": "metal_kernel", "name": "myop", "source": _SRC_MLX_1, "lazy": True,
            }),
        },
        {
            "phase": "mark", "pid": 200, "seq": 10,
            "label": "airlean:kcall " + json.dumps({
                "api": "metal_kernel", "name": "myop", "source": _SRC_MLX_2, "lazy": True,
            }),
        },
        {
            "phase": "mark", "pid": 200, "seq": 10,
            "label": "airlean:kcall " + json.dumps({
                "api": "metal_kernel", "name": "unused_dead_kernel", "source": "out[0] = 0;", "lazy": True,
            }),
        },
    ])

    # Unrelated kernel at seq 11, then myop #2 runs BEFORE myop #1 (reordered by lazy graph),
    # and unused_dead_kernel never dispatches at all -> ZERO findings.
    wrapped_1 = f"// mlx header\nkernel void custom_kernel_myop_f32() {{\n{_SRC_MLX_1}\n}}"
    wrapped_2 = f"// mlx header\nkernel void custom_kernel_myop_f32() {{\n{_SRC_MLX_2}\n}}"
    clean_ds = [
        _mk_dispatch("add_f32", 11, "kernel void add_f32() { /* unrelated */ }", pid=200),
        _mk_dispatch("custom_kernel_myop_f32", 12, wrapped_2, pid=200),
        _mk_dispatch("custom_kernel_myop_f32", 13, wrapped_1, pid=200),
    ]
    assert kernelid.findings(rec, clean_ds) == []

    # Buggy lazy cache collision: pipeline ran _SRC_MLX_STALE (neither _SRC_MLX_1 nor _SRC_MLX_2)
    # -> SUSPECT only (never DEFINITE for lazy evaluation).
    wrapped_stale = f"// mlx header\nkernel void custom_kernel_myop_f32() {{\n{_SRC_MLX_STALE}\n}}"
    stale_ds = [_mk_dispatch("custom_kernel_myop_f32", 12, wrapped_stale, pid=200)]
    fs = kernelid.findings(rec, stale_ds)
    assert len(fs) == 1
    assert fs[0].tier == SUSPECT
    assert fs[0].kind == "kernel-identity-mismatch"
    assert fs[0].details["lazy"] is True


@pytest.mark.gpu
def test_live_compile_shader_and_mlx_metal_kernel_clean(tmp_path):
    """Live GPU recording of valid torch.mps.compile_shader and lazy mx.fast.metal_kernel calls
    emits `airlean:kcall` marks and produces 0 kernel-identity-mismatch findings."""
    pytest.importorskip("torch")
    pytest.importorskip("mlx")
    import sys

    from airlean.record import reader as recording
    from airlean.record.recorder import record

    # 1. PyTorch eager compile_shader (two distinct kernels)
    rec_t = tmp_path / "torch_custom.jsonl"
    code_t = """
import torch
lib1 = torch.mps.compile_shader(
    "kernel void k1(device float *a [[buffer(0)]], uint i [[thread_position_in_grid]]) { a[i] = a[i] + 1.0f; }"
)
lib2 = torch.mps.compile_shader(
    "kernel void k2(device float *a [[buffer(0)]], uint i [[thread_position_in_grid]]) { a[i] = a[i] * 2.0f; }"
)
x = torch.ones(16, device='mps', dtype=torch.float32)
lib1.k1(x, threads=16)
lib2.k2(x, threads=16)
torch.mps.synchronize()
"""
    record(code_t, str(rec_t), snapshot=True, python=sys.executable)
    ds_t = recording.read_dispatches(rec_t)
    marks_t = [m for m in recording.iter_meta(rec_t)
               if m.get("phase") == "mark" and str(m.get("label") or "").startswith("airlean:kcall ")]
    assert len(marks_t) >= 2
    assert kernelid.findings(rec_t, ds_t) == []

    # 2. MLX lazy metal_kernel (two queued calls evaluated together lazily)
    rec_m = tmp_path / "mlx_custom.jsonl"
    code_m = """
import mlx.core as mx
k1 = mx.fast.metal_kernel(
    name="idtest", input_names=["inp"], output_names=["out"],
    source="uint i = thread_position_in_grid.x; out[i] = inp[i] + 1.0f;",
)
k2 = mx.fast.metal_kernel(
    name="idtest", input_names=["inp"], output_names=["out"],
    source="uint i = thread_position_in_grid.x; out[i] = inp[i] + 2.0f;",
)
x = mx.ones((16,), dtype=mx.float32)
mx.eval(x)
y1 = k1(inputs=[x], grid=(16, 1, 1), threadgroup=(16, 1, 1), output_shapes=[(16,)], output_dtypes=[mx.float32])[0]
y2 = k2(inputs=[x], grid=(16, 1, 1), threadgroup=(16, 1, 1), output_shapes=[(16,)], output_dtypes=[mx.float32])[0]
mx.eval(y2, y1)
"""
    record(code_m, str(rec_m), snapshot=True, python=sys.executable)
    ds_m = recording.read_dispatches(rec_m)
    marks_m = [m for m in recording.iter_meta(rec_m)
               if m.get("phase") == "mark" and str(m.get("label") or "").startswith("airlean:kcall ")]
    assert len(marks_m) >= 2
    assert kernelid.findings(rec_m, ds_m) == []
    res_m = analyze.run_pipeline(ds_m, str(rec_m), analyze.Options(gpu=False, workers=1))
    assert not [f for f in res_m.findings if f.kind == "kernel-identity-mismatch"]


def test_compile_shader_expanded_include_and_uniquify_are_clean_while_body_mismatch_is_definite(tmp_path):
    """Framework-expanded #include directives (e.g. PyTorch Inductor `#include <c10/metal/utils.h>`)
    and `uniquify_kernel_names` renames do not false-positive; a mismatched body stays DEFINITE."""
    from airlean.targets.driver import uniquify_kernel_names

    expected_a = (
        "\n    #include <c10/metal/utils.h>\n"
        "    kernel void generated_kernel(device float *a [[buffer(0)]], uint i [[thread_position_in_grid]]) {\n"
        "        a[i] = a[i] + 1.0f;\n"
        "    }\n"
    )
    expected_b = (
        "\n    #include <c10/metal/utils.h>\n"
        "    kernel void generated_kernel(device float *a [[buffer(0)]], uint i [[thread_position_in_grid]]) {\n"
        "        a[i] = a[i] * 3.0f;\n"
        "    }\n"
    )
    header = "// expanded c10/metal/utils.h\n#define C10_METAL_CONSTEXPR constant constexpr\n"
    pipe_a = header + expected_a.split("#include <c10/metal/utils.h>\n", 1)[1]
    pipe_b = header + expected_b.split("#include <c10/metal/utils.h>\n", 1)[1]

    rec = tmp_path / "inductor.jsonl"
    _write_meta(rec, [
        {
            "phase": "mark", "pid": 300, "seq": 1,
            "label": "airlean:kcall " + json.dumps({
                "api": "compile_shader", "name": "generated_kernel",
                "source": expected_a, "lazy": False, "s0": 0, "s1": 1,
            }),
        },
        {
            "phase": "mark", "pid": 300, "seq": 2,
            "label": "airlean:kcall " + json.dumps({
                "api": "compile_shader", "name": "generated_kernel",
                "source": expected_b, "lazy": False, "s0": 1, "s1": 2,
            }),
        },
    ])
    ds = [
        _mk_dispatch("generated_kernel", 0, pipe_a, pid=300),
        _mk_dispatch("generated_kernel", 1, pipe_b, pid=300),
    ]
    assert uniquify_kernel_names(ds) == 2
    assert kernelid.findings(rec, ds) == []

    # Swapped pipeline bodies still trigger DEFINITE mismatch despite the #include directive.
    ds_bad = [
        _mk_dispatch("generated_kernel", 0, pipe_b, pid=300),
        _mk_dispatch("generated_kernel", 1, pipe_a, pid=300),
    ]
    fs = kernelid.findings(rec, ds_bad)
    assert len(fs) == 2
    assert all(f.kind == "kernel-identity-mismatch" and f.tier == DEFINITE for f in fs)


def test_include_only_expected_source_does_not_match_arbitrary_pipeline(tmp_path):
    """LBUG025: expected source containing only #include directives must not match any pipeline."""
    rec = tmp_path / "inc_only.jsonl"
    _write_meta(rec, [{
        "phase": "mark", "pid": 400, "seq": 1,
        "label": "airlean:kcall " + json.dumps({
            "api": "compile_shader", "name": "k",
            "source": "#include <metal_stdlib>\n", "lazy": False, "s0": 0, "s1": 1,
        }),
    }])
    ds = [_mk_dispatch("k", 0, "kernel void k() {}", pid=400)]
    fs = kernelid.findings(rec, ds)
    assert len(fs) == 1 and fs[0].kind == "kernel-identity-mismatch" and fs[0].tier == DEFINITE

