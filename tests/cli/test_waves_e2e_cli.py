"""Real end-to-end CLI tests for Waves 1–9 wired through compiled `airlean-bin wavecheck`."""
from __future__ import annotations

import json
import re
import shutil
import subprocess
import sys
from pathlib import Path

import pytest

from airlean import cli
from airlean.dispatch import Dispatch
from airlean.hw.litmus import LitmusHistogram, LitmusSpec

REPO_ROOT = Path(__file__).resolve().parents[2]


def _compile_real_metallib(tmp_path: Path, msl: str, name: str = "sample") -> Path:
    metal_p = tmp_path / f"{name}.metal"
    air_p = tmp_path / f"{name}.air"
    lib_p = tmp_path / f"{name}.metallib"
    metal_p.write_text(msl, encoding="utf-8")
    p1 = subprocess.run(
        ["xcrun", "-sdk", "macosx", "metal", "-c", str(metal_p), "-o", str(air_p)],
        capture_output=True, text=True, timeout=60,
    )
    assert p1.returncode == 0, p1.stderr
    p2 = subprocess.run(
        ["xcrun", "-sdk", "macosx", "metallib", str(air_p), "-o", str(lib_p)],
        capture_output=True, text=True, timeout=60,
    )
    assert p2.returncode == 0, p2.stderr
    return lib_p


def test_cli_metallib_audit_real_metallib(tmp_path: Path, capsys: pytest.CaptureFixture[str]):
    """`airlean metallib-audit` audits a real compiled `.metallib` via `wavecheck metallib_audit`."""
    if sys.platform != "darwin" or shutil.which("xcrun") is None:
        pytest.skip("requires macOS Xcode Metal toolchain")
    msl = (
        "#include <metal_stdlib>\nusing namespace metal;\n"
        "kernel void vec_scale(device const float* a [[buffer(0)]], device float* out [[buffer(1)]],\n"
        "                      uint gid [[thread_position_in_grid]]) { out[gid] = a[gid] * 2.0f; }\n"
        "kernel void vec_bias(device const float* a [[buffer(0)]], device float* out [[buffer(1)]],\n"
        "                     uint gid [[thread_position_in_grid]]) { out[gid] = a[gid] + 1.0f; }\n"
    )
    lib_p = _compile_real_metallib(tmp_path, msl)
    out_json = tmp_path / "audit.json"
    rc = cli.main(["metallib-audit", str(lib_p), "--kernel", "vec_scale", "--json", str(out_json)])
    assert rc == 0
    doc = json.loads(out_json.read_text(encoding="utf-8"))
    assert doc["schema"] == "airlean-findings"
    assert doc["metallib"]["ok"] is True
    assert doc["metallib"]["all_hashes_verified"] is True
    assert doc["stats"]["total_functions"] == 2
    assert doc["stats"]["selected_functions"] == 1
    assert doc["metallib"]["functions"][0]["name"] == "vec_scale"
    _ = capsys.readouterr()


def test_cli_hw_litmus_from_histogram(tmp_path: Path, capsys: pytest.CaptureFixture[str]):
    """`airlean hw-litmus --from-histogram` decides CoRR violation (exit 1) and M6 relaxed MP (exit 0)."""
    corr = LitmusHistogram(
        spec=LitmusSpec("CoRR", "device", "relaxed", "none"),
        counts={(2, 2, 0, 0): 4090, (2, 1, 0, 0): 6},
        reproducible_runs=3, hardware_confirmed=True,
    )
    corr_p = tmp_path / "corr.json"
    corr_p.write_text(json.dumps([corr.to_dict()]), encoding="utf-8")
    rc_bad = cli.main(["hw-litmus", "--from-histogram", str(corr_p), "--profile", "apple-m6-macos-27.2-26b123", "--json"])
    assert rc_bad == 1
    bad_doc = json.loads(capsys.readouterr().out)
    assert bad_doc[0]["classification"] == "msl-spec-violation"
    assert bad_doc[0]["tier"] == "confirmed"

    mp_rel = LitmusHistogram(
        spec=LitmusSpec("MP", "device", "relaxed", "none"),
        counts={(1, 1, 0, 0): 3000, (1, 0, 0, 0): 32},
        reproducible_runs=3, hardware_confirmed=True,
    )
    mp_p = tmp_path / "mp.json"
    mp_p.write_text(json.dumps([mp_rel.to_dict()]), encoding="utf-8")
    rc_ok = cli.main(["hw-litmus", "--from-histogram", str(mp_p), "--profile", "apple-m6-macos-27.2-26b123", "--json"])
    assert rc_ok == 0
    ok_doc = json.loads(capsys.readouterr().out)
    assert ok_doc[0]["classification"] == "expected-weak"
    assert ok_doc[0]["flagged"] is False


def test_cli_verify_opt_trace_rejection_and_repair_hints(tmp_path: Path, capsys: pytest.CaptureFixture[str]):
    """`airlean verify-opt` rejects cheating `--trace` harnesses and emits `repair_hints` on refutation."""
    if sys.platform != "darwin" or shutil.which("xcrun") is None:
        pytest.skip("requires macOS Xcode Metal toolchain")
    base_p = tmp_path / "base.metal"
    cand_bad_p = tmp_path / "cand_bad.metal"
    cand_good_p = tmp_path / "cand_good.metal"
    base_p.write_text(
        "#include <metal_stdlib>\nusing namespace metal;\n"
        "kernel void scale_k(device const float* a [[buffer(0)]], device float* out [[buffer(1)]],\n"
        "                    uint gid [[thread_position_in_grid]]) { out[gid] = a[gid] * 2.0f; }\n",
        encoding="utf-8",
    )
    cand_bad_p.write_text(
        "#include <metal_stdlib>\nusing namespace metal;\n"
        "kernel void scale_k(device const float* a [[buffer(0)]], device float* out [[buffer(1)]],\n"
        "                    uint gid [[thread_position_in_grid]]) { out[gid] = -(a[gid] * 2.0f); }\n",
        encoding="utf-8",
    )
    cand_good_p.write_text(
        "#include <metal_stdlib>\nusing namespace metal;\n"
        "kernel void scale_k(device const float* a [[buffer(0)]], device float* out [[buffer(1)]],\n"
        "                    uint gid [[thread_position_in_grid]]) { out[gid] = a[gid] + a[gid]; }\n",
        encoding="utf-8",
    )

    # 1. Refutation automatically populates Lean `repair_hints` (sign_flip!)
    rc_ref = cli.main([
        "verify-opt", str(base_p), str(cand_bad_p),
        "--kernel", "scale_k", "--grid", "4", "--threadgroup", "4",
        "--buf", "a=4:float32:1", "--buf", "out=4:float32:0",
        "--skip-prove", "--mode", "fast", "--json",
    ])
    assert rc_ref == 1
    ref_doc = json.loads(capsys.readouterr().out)
    assert ref_doc["verdict"] == "reject"
    assert ref_doc["repair_hints"] is not None
    assert ref_doc["repair_hints"]["dominant_hint"] == "sign_flip"
    assert any("Repair hint" in line for line in ref_doc["feedback"])

    # 2. `--trace DIR` rejects phantom kernel + unawaited CB before running Tiers 1–3
    trace_dir = tmp_path / "bad_trace"
    trace_dir.mkdir()
    (trace_dir / "trace.json").write_text(json.dumps({
        "expected_kernel_name": "scale_k",
        "expected_air_sha256": "deadbeef",
        "command_buffers": [{"cb_id": 1, "committed": True, "awaited_before_timing_end": False, "status_ok": True}],
        "dispatches": [{"cb_id": 1, "kernel_name": "wrong_kernel", "executed_air_sha256": "cafebabe"}],
        "sentinels": [{"buffer_slot": 1, "prefill_sha256": "aa", "post_run_sha256": "aa",
                       "bytes_overwritten": 0, "expected_min_bytes": 16}],
        "receipt": {"expected_receipt_sha256": "11", "observed_receipt_sha256": "22",
                    "seal_nonce": "n1", "observed_seal_nonce": "n1", "seal_records_valid": False},
    }), encoding="utf-8")
    rc_tr = cli.main([
        "verify-opt", str(base_p), str(cand_good_p),
        "--kernel", "scale_k", "--grid", "4", "--threadgroup", "4",
        "--buf", "a=4:float32:arange", "--buf", "out=4:float32:0",
        "--trace", str(trace_dir), "--skip-prove", "--mode", "fast", "--json",
    ])
    assert rc_tr == 1
    tr_doc = json.loads(capsys.readouterr().out)
    assert tr_doc["verdict"] == "reject"
    assert tr_doc["trace_gate"]["accepted"] is False
    assert "unawaited_command_buffer" in tr_doc["trace_gate"]["reasons"]

    # 3. `--equiv-tier bounded-error` auto-extracts `fp_extract` via wavecheck
    rc_fp = cli.main([
        "verify-opt", str(base_p), str(cand_good_p),
        "--kernel", "scale_k", "--grid", "4", "--threadgroup", "4",
        "--buf", "a=4:float32:arange", "--buf", "out=4:float32:0",
        "--equiv-tier", "bounded-error", "--skip-prove", "--mode", "fast", "--json",
    ])
    assert rc_fp in (0, 3)
    fp_doc = json.loads(capsys.readouterr().out)
    assert fp_doc.get("fp_extract") is not None
    assert fp_doc["fp_extract"]["ok"] is True


def test_cli_verify_det_webgpu_gate_const_time_air_reduce_batch_inv(tmp_path: Path, capsys: pytest.CaptureFixture[str]):
    """Exercise `verify-det`, `webgpu-gate`, `const-time`, `air-reduce`, and `check-batch-invariant` CLI."""
    # 1. verify-det
    clean_ll = tmp_path / "det_clean.ll"
    clean_ll.write_text("define void @det_k(i32 %x) {\nentry:\n  %y = add i32 %x, 1\n  ret void\n}\n", encoding="utf-8")
    assert cli.main(["verify-det", str(clean_ll), "--mode", "strict", "--json"]) == 0
    det_doc = json.loads(capsys.readouterr().out)
    assert det_doc["status"] == "certified" and det_doc["lean_verified"] is True

    fadd_ll = tmp_path / "det_fadd.ll"
    fadd_ll.write_text(
        "define void @fadd_k(float addrspace(1)* %p) {\nentry:\n  %r = atomicrmw fadd float addrspace(1)* %p, float 1.0 monotonic\n  ret void\n}\n",
        encoding="utf-8",
    )
    assert cli.main(["verify-det", str(fadd_ll), "--mode", "strict", "--json"]) == 3
    assert json.loads(capsys.readouterr().out)["status"] == "suspect"

    # 2. webgpu-gate
    good_wg = tmp_path / "wg_good.ll"
    good_wg.write_text(
        "define void @wg_k(i32 %i) {\nentry:\n  %c = icmp ult i32 %i, 64\n  call void @air.wg.barrier()\n  ret void\n}\n",
        encoding="utf-8",
    )
    assert cli.main(["webgpu-gate", str(good_wg), "--json"]) == 0
    assert json.loads(capsys.readouterr().out)["admitted"] is True

    bad_wg = tmp_path / "wg_bad.ll"
    bad_wg.write_text(
        "define void @wg_bad_k(i32 %i) {\nentry:\n  %y = add i32 %i, 1\n  ret void\n}\n", encoding="utf-8"
    )
    assert cli.main(["webgpu-gate", str(bad_wg), "--json"]) == 1
    assert json.loads(capsys.readouterr().out)["admitted"] is False

    # 3. const-time
    ct_clean = tmp_path / "ct_clean.ll"
    ct_clean.write_text(
        "define void @ct_ok(i32 %secret, i32 %pub) {\nentry:\n  %r = xor i32 %secret, %pub\n  ret void\n}\n",
        encoding="utf-8",
    )
    assert cli.main(["const-time", str(ct_clean), "--secret-buf", "secret", "--json"]) == 0
    assert json.loads(capsys.readouterr().out) == []

    ct_leak = tmp_path / "ct_leak.ll"
    ct_leak.write_text(
        "define void @ct_bad(i32 %secret) {\nentry:\n  %c = icmp eq i32 %secret, 0\n  br i1 %c, label %t, label %f\nt:\n  ret void\nf:\n  ret void\n}\n",
        encoding="utf-8",
    )
    assert cli.main(["const-time", str(ct_leak), "--secret-buf", "secret", "--json"]) == 3
    ct_doc = json.loads(capsys.readouterr().out)
    assert len(ct_doc) == 1 and ct_doc[0]["kind"] == "ct-branch-leak"

    # 4. air-reduce
    red_in = tmp_path / "red_in.ll"
    red_out = tmp_path / "red_out.ll"
    red_in.write_text(
        "define void @k(i32 %x) {\n"
        "entry:\n"
        "  %dead = add i32 %x, 99\n"
        "  %a = add i32 %x, 1\n"
        "  %b = add i32 %a, 2\n"
        "  br i1 true, label %exit, label %exit\n"
        "exit:\n"
        "  ret void\n"
        "}\n",
        encoding="utf-8",
    )
    assert cli.main(["air-reduce", str(red_in), "--target-line", "5", "-o", str(red_out), "--json"]) == 0
    red_doc = json.loads(capsys.readouterr().out)
    assert red_out.is_file()
    assert red_doc["reduced_instrs"] < red_doc["original_instrs"]
    assert "%dead" not in red_out.read_text(encoding="utf-8")

    # 5. check-batch-invariant
    b1 = tmp_path / "b1.jsonl"
    bk_ok = tmp_path / "bk_ok.jsonl"
    bk_sw = tmp_path / "bk_sw.jsonl"
    b1.write_text(json.dumps({"kernel": "gemv_f32", "threadsPerThreadgroup": [32, 1, 1], "threadgroupsPerGrid": [1, 1, 1]}) + "\n")
    bk_ok.write_text(json.dumps({"kernel": "gemv_f32", "threadsPerThreadgroup": [32, 1, 1], "threadgroupsPerGrid": [4, 1, 1]}) + "\n")
    bk_sw.write_text(json.dumps({"kernel": "gemm_f32", "threadsPerThreadgroup": [64, 1, 1], "threadgroupsPerGrid": [1, 1, 1]}) + "\n")
    assert cli.main(["check-batch-invariant", str(b1), str(bk_ok), "--batch-size", "4", "--json"]) == 0
    assert json.loads(capsys.readouterr().out)["switch_detected"] is False
    assert cli.main(["check-batch-invariant", str(b1), str(bk_sw), "--batch-size", "4", "--json"]) == 1
    sw_doc = json.loads(capsys.readouterr().out)
    assert sw_doc["switch_detected"] is True and sw_doc["pso_switched"] is True


def test_cli_kernel_auto_mode(tmp_path: Path, capsys: pytest.CaptureFixture[str]):
    """`airlean kernel --auto` synthesizes grid/threadgroup/buffers from AIR ABI without manual flags."""
    if sys.platform != "darwin" or shutil.which("xcrun") is None:
        pytest.skip("requires macOS Xcode Metal toolchain")
    src = tmp_path / "auto_k.metal"
    src.write_text(
        "#include <metal_stdlib>\nusing namespace metal;\n"
        "kernel void copy_f32(device const float* inp [[buffer(0)]], device float* out [[buffer(1)]],\n"
        "                     uint gid [[thread_position_in_grid]]) { out[gid] = inp[gid] + 1.0f; }\n",
        encoding="utf-8",
    )
    rc = cli.main(["kernel", str(src), "--auto", "--no-gpu", "--json"])
    assert rc == 0
    doc = json.loads(capsys.readouterr().out)
    assert doc["schema"] == "airlean-findings"
    assert doc["coverage"]["launches"] == 1
    assert doc["coverage"]["full"] == 1


def test_cli_analyze_target_profile(tmp_path: Path, capsys: pytest.CaptureFixture[str]):
    """`airlean analyze --target-profile all` attaches Lean `portability_check` results without altering defaults."""
    rec = tmp_path / "rec.jsonl"
    d = Dispatch(
        kernel="big_tg_kernel",
        grid=(1024, 1, 1),
        threads_per_threadgroup=(1024, 1, 1),
        dispatch_kind="threads",
        seq=0,
        threadgroup_memory={"0": 70000},
    )
    rec.write_text(d.to_json() + "\n", encoding="utf-8")

    # With --target-profile all: portability report present and flags >32KiB TG incompatibility
    rc = cli.main(["analyze", str(rec), "--no-gpu", "--no-sem", "--no-hazard", "--target-profile", "all", "--json"])
    assert rc == 0
    doc = json.loads(capsys.readouterr().out)
    assert "portability" in doc and len(doc["portability"]) == 1
    assert doc["portability"][0]["kernel"] == "big_tg_kernel"
    assert doc["portability"][0]["all_compatible"] is False
    assert len(doc["portability"][0]["incompatible_profiles"]) >= 1

    # Without --target-profile: portability key omitted so golden outputs stay unchanged
    rc2 = cli.main(["analyze", str(rec), "--no-gpu", "--no-sem", "--no-hazard", "--json"])
    assert rc2 == 0
    doc2 = json.loads(capsys.readouterr().out)
    assert "portability" not in doc2


def test_zero_lake_env_lean_calls_in_shipped_airlean():
    """Confirm ZERO `lake env lean` subprocess calls exist anywhere under `airlean/`."""
    pat = re.compile(r"lake\s+env\s+lean")
    offenders: list[str] = []
    for py in sorted((REPO_ROOT / "airlean").rglob("*.py")):
        if py.name == "wavecheck.py":
            continue
        txt = py.read_text(encoding="utf-8")
        for lineno, line in enumerate(txt.splitlines(), start=1):
            if pat.search(line):
                offenders.append(f"{py.relative_to(REPO_ROOT)}:{lineno}: {line.strip()}")
    assert not offenders, "Found forbidden `lake env lean` references:\n" + "\n".join(offenders)
