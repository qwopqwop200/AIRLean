"""Tests for recorded kernel build failures and Lean verdict rules."""
from __future__ import annotations

import json
import sys
from pathlib import Path

import pytest

from airlean import analyze
from airlean.checks import buildfail
from airlean.dispatch import DEFINITE, SUSPECT
from airlean.engine import findings
from airlean.lean import seal
from airlean.record import recorder


def _write_meta(tmp_path: Path, lines: list[dict]) -> Path:
    rec = tmp_path / "rec.jsonl"
    rec.write_text("")
    meta = Path(str(rec) + ".meta.jsonl")
    meta.write_text("\n".join(json.dumps(x) for x in lines) + "\n")
    return rec


def test_build_failure_matching_exit_is_definite_and_sealed(tmp_path: Path):
    err = "program_source:3:5: error: use of undeclared identifier 'missing_symbol'"
    rec = _write_meta(tmp_path, [
        {"phase": "start", "pid": 1, "epoch": 1, "format": "airlean-recording", "format_version": "2.5"},
        {
            "phase": "build-failed",
            "pid": 1,
            "epoch": 1,
            "seq": 0,
            "kind": "library",
            "api": "newLibraryWithSource:options:error:",
            "caller_image": "/opt/lib/libmlx.dylib",
            "error": err,
            "domain": "MTLLibraryErrorDomain",
            "code": 3,
        },
        {"phase": "exit", "pid": 1, "epoch": 1, "dispatches": 0, "command_buffers": 0},
        {
            "phase": "program-exit",
            "returncode": 1,
            "stderr_tail": f"RuntimeError: Failed to compile: {err}\n",
        },
    ])
    with seal.session() as seal_log:
        fs = buildfail.findings(rec)
        assert len(fs) == 1
        f = fs[0]
        assert f.kind == "kernel-build-failed"
        assert f.tier == DEFINITE
        assert f.details["apple"] is False
        assert f.details["matched_exit"] is True
        guarded = findings.guard_tiers(fs)
        assert guarded[0].tier == DEFINITE
        seal.verify_seals(guarded, seal_log)


def test_missing_function_matching_exit_is_definite(tmp_path: Path):
    rec = _write_meta(tmp_path, [
        {"phase": "start", "pid": 1, "epoch": 1, "format": "airlean-recording", "format_version": "2.5"},
        {
            "phase": "build-failed",
            "pid": 1,
            "epoch": 1,
            "seq": 0,
            "kind": "function",
            "api": "newFunctionWithName:",
            "name": "block_sort_bool_128",
            "library_path": "/opt/lib/mlx.metallib",
            "caller_image": "/opt/lib/libmlx.dylib",
        },
        {"phase": "exit", "pid": 1, "epoch": 1, "dispatches": 0, "command_buffers": 0},
        {
            "phase": "program-exit",
            "returncode": 1,
            "stderr_tail": "RuntimeError: Unable to load kernel function block_sort_bool_128\n",
        },
    ])
    fs = buildfail.findings(rec)
    assert len(fs) == 1
    assert fs[0].tier == DEFINITE
    assert fs[0].kernel == "block_sort_bool_128"


def test_fp_regression_recovered_feature_probe_is_suspect(tmp_path: Path):
    """A recovered feature probe (build returns nil, program handles it and exits 0) must stay
    SUSPECT and never become DEFINITE."""
    rec = _write_meta(tmp_path, [
        {"phase": "start", "pid": 1, "epoch": 1, "format": "airlean-recording", "format_version": "2.5"},
        {
            "phase": "build-failed",
            "pid": 1,
            "epoch": 1,
            "seq": 0,
            "kind": "function",
            "api": "newFunctionWithName:",
            "name": "optional_bf16_fast_kernel",
            "library_path": "/opt/lib/mlx.metallib",
            "caller_image": "/opt/lib/libmlx.dylib",
        },
        {"phase": "exit", "pid": 1, "epoch": 1, "dispatches": 1, "command_buffers": 1},
    ])
    fs = buildfail.findings(rec)
    assert len(fs) == 1
    assert fs[0].tier == SUSPECT


def test_fp_regression_unrelated_exit_and_apple_library_stay_suspect(tmp_path: Path):
    # 1. Unrelated non-zero exit (stderr does not match the earlier probe failure) -> SUSPECT
    (tmp_path / "u").mkdir(exist_ok=True)
    rec1 = _write_meta(tmp_path / "u", [
        {"phase": "start", "pid": 1, "epoch": 1},
        {
            "phase": "build-failed",
            "kind": "library",
            "api": "newLibraryWithSource:options:error:",
            "caller_image": "/opt/lib/libcustom.dylib",
            "error": "program_source:1:1: error: unknown feature bfloat_nax",
        },
        {"phase": "program-exit", "returncode": 1, "stderr_tail": "ValueError: bad user CLI flag --foo\n"},
    ])
    assert buildfail.findings(rec1)[0].tier == SUSPECT

    # 2. Apple system library/caller -> SUSPECT even when stderr matches
    (tmp_path / "a").mkdir(exist_ok=True)
    err = "program_source:2:3: error: internal apple compiler failure"
    rec2 = _write_meta(tmp_path / "a", [
        {"phase": "start", "pid": 1, "epoch": 1},
        {
            "phase": "build-failed",
            "kind": "pipeline",
            "api": "newComputePipelineStateWithFunction:error:",
            "name": "mps_internal_kernel",
            "library_path": "/System/Library/Frameworks/MetalPerformanceShaders.framework/default.metallib",
            "caller_image": "/System/Library/Frameworks/MetalPerformanceShaders.framework/MPS",
            "error": err,
        },
        {"phase": "program-exit", "returncode": 1, "stderr_tail": err + "\n"},
    ])
    assert buildfail.findings(rec2)[0].tier == SUSPECT

    # 3. Unrelated traceback mentioning function name on one line and "library" on another -> SUSPECT
    (tmp_path / "m").mkdir(exist_ok=True)
    rec3 = _write_meta(tmp_path / "m", [
        {"phase": "start", "pid": 1, "epoch": 1},
        {
            "phase": "build-failed",
            "kind": "function",
            "api": "newFunctionWithName:",
            "name": "fast_norm",
            "library_path": "/opt/lib/custom.metallib",
            "caller_image": "/opt/lib/libcustom.dylib",
        },
        {
            "phase": "program-exit",
            "returncode": 1,
            "stderr_tail": (
                '  File "/Library/Frameworks/Python.framework/lib/python3.12/runpy.py", line 1\n'
                "ValueError: fast_norm got negative batch size\n"
            ),
        },
    ])
    assert buildfail.findings(rec3)[0].tier == SUSPECT


@pytest.mark.gpu
def test_live_recorder_captures_build_failure_and_feature_probe(tmp_path: Path):
    pytest.importorskip("torch")
    # 1. Fatal kernel build failure (program exits 1 with the compiler error) -> DEFINITE
    rec_fail = tmp_path / "fail.jsonl"
    code_fail = (
        "import torch\n"
        "torch.mps.compile_shader('kernel void broken_k() { undeclared_xyz_999(); }')\n"
    )
    ds_fail = recorder.record([sys.executable, "-c", code_fail], str(rec_fail), check=False, partial=True)
    res_fail = analyze.run_pipeline(ds_fail, rec=str(rec_fail), opts=analyze.Options(gpu=False, sem=False))
    bf_fail = [f for f in res_fail.findings if f.kind == "kernel-build-failed"]
    assert bf_fail, "expected recorded build-failed finding on broken shader"
    assert any(f.tier == DEFINITE for f in bf_fail), f"expected DEFINITE, got: {bf_fail}"

    # 2. Recovered feature probe (program catches compile error and exits 0) -> SUSPECT only
    rec_probe = tmp_path / "probe.jsonl"
    code_probe = (
        "import torch\n"
        "try:\n"
        "    torch.mps.compile_shader('kernel void probe_k() { undeclared_probe_888(); }')\n"
        "except Exception:\n"
        "    pass\n"
        "x = torch.ones(4, device='mps') + 1\n"
        "torch.mps.synchronize()\n"
    )
    ds_probe = recorder.record([sys.executable, "-c", code_probe], str(rec_probe), check=True)
    res_probe = analyze.run_pipeline(ds_probe, rec=str(rec_probe), opts=analyze.Options(gpu=False, sem=False))
    bf_probe = [f for f in res_probe.findings if f.kind == "kernel-build-failed"]
    assert bf_probe, "expected recorded build-failed event for caught feature probe"
    assert all(f.tier == SUSPECT for f in bf_probe), f"feature probe must stay SUSPECT: {bf_probe}"
