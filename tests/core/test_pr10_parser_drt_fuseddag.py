"""Tests for PR-10: external parser roundtrip & WF, Lean DRT & airsmith megakernel,
Lean fused-DAG interval verifier (kDag) & Observed fused-dag rule, data-dep controllability,
explain --preview, kernel --batch findings-v1, and prove counterexample type decoding."""
from __future__ import annotations

import json
import struct
import subprocess
from pathlib import Path

import jsonschema
import numpy as np
import pytest

from airlean import cli
from airlean.checks import controllability, prove
from airlean.cli import parser as cli_parser
from airlean.dispatch import DEFINITE, BufferBinding, Dispatch, Finding
from airlean.fuzz import fused_dag
from airlean.lean import exe as leanexe
from airlean.lean import fuzzwire, observed

REPO = Path(__file__).resolve().parents[2]


# --------------------------------------------------------------------------- V57: IR/WF & AirParse

@pytest.mark.toolchain
def test_airparse_wf_print_json_and_external_roundtrip(tmp_path: Path):
    from airlean.air.compile import compile_metal
    from scripts import parse_crosscheck

    src = (
        "#include <metal_stdlib>\nusing namespace metal;\n"
        "kernel void pr10_k(device const float *a [[buffer(0)]], device float *b [[buffer(1)]],\n"
        "                   uint i [[thread_position_in_grid]]) {\n"
        "  float x = a[i];\n"
        "  if (x > 0.0f) b[i] = x + 1.0f; else b[i] = x - 1.0f;\n"
        "}\n"
    )
    ll = compile_metal(text=src, fast_math=False, out_dir=tmp_path)
    airparse = leanexe.path("airparse")

    # --wf passes on valid compiled AIR (airparse reads paths from stdin)
    r_wf = subprocess.run([airparse, "--wf"], input=f"{ll}\n", capture_output=True, text=True, check=True, timeout=120)
    assert "wf ok" in r_wf.stdout, r_wf.stdout

    # --json includes instruction flags and icmp/fcmp pred
    r_js = subprocess.run([airparse, "--json"], input=f"{ll}\n", capture_output=True, text=True, check=True, timeout=120)
    doc = json.loads(r_js.stdout.strip())
    insns = [
        ins
        for fn in doc["functions"]
        for blk in fn["blocks"]
        for ins in blk["instrs"]
    ]
    assert any("flags" in ins for ins in insns)
    assert any(ins["op"] in ("icmp", "fcmp") and ins.get("pred") for ins in insns)

    # --print -> metal-as -> metal-opt -S external roundtrip
    ok, err = parse_crosscheck.external_print_roundtrip(ll)
    assert ok, err


def test_airparse_wf_rejects_broken_ir(tmp_path: Path):
    bad = tmp_path / "bad.ll"
    bad.write_text(
        "define void @broken() {\n"
        "entry:\n"
        "  br label %nonexistent\n"
        "}\n",
        encoding="utf-8",
    )
    airparse = leanexe.path("airparse")
    r = subprocess.run([airparse, "--wf"], input=f"{bad}\n", capture_output=True, text=True, check=True, timeout=120)
    assert "wf ok" not in r.stdout
    assert "unknown label" in r.stdout


# --------------------------------------------------------------------------- V58: drtest & airsmith

@pytest.mark.toolchain
def test_drtest_batch_and_airsmith_megakernel(tmp_path: Path):
    from airlean.air.compile import compile_metal
    from tests import airsmith

    buggy = (
        "#include <metal_stdlib>\nusing namespace metal;\n"
        "kernel void k_oob(device uint *a [[buffer(0)]], uint i [[thread_position_in_grid]]) {\n"
        "  a[i + 16] = i;\n"
        "}\n"
        "kernel void k_ok(device uint *a [[buffer(0)]], uint i [[thread_position_in_grid]]) {\n"
        "  a[i] = i;\n"
        "}\n"
    )
    ll = compile_metal(text=buggy, out_dir=tmp_path)
    leanexe.ensure_shims(names=("drtest",))
    drtest = leanexe.path("drtest")
    from airlean.engine.runopts import SemOptions
    from airlean.lean import monitor as monitorlean

    d_oob = Dispatch(
        kernel="k_oob", library_kind="source", source=buggy,
        dispatch_kind="threads", grid=(8, 1, 1), threads_per_threadgroup=(8, 1, 1),
        buffers=[BufferBinding(index=0, length=32, buffer_id="b0", alloc_length=32, data=bytes(32), data_valid=True)],
    )
    d_ok = Dispatch(
        kernel="k_ok", library_kind="source", source=buggy,
        dispatch_kind="threads", grid=(8, 1, 1), threads_per_threadgroup=(8, 1, 1),
        buffers=[BufferBinding(index=0, length=32, buffer_id="b0", alloc_length=32, data=bytes(32), data_valid=True)],
    )
    c_oob = tmp_path / "case_oob"
    c_ok = tmp_path / "case_ok"
    c_oob.mkdir()
    c_ok.mkdir()
    opt = SemOptions(fills=(), tg_extra_time=0.0, tg_threads=1)
    monitorlean.write_launch(c_oob, str(ll), d_oob, [(0, 0, 0)], 200_000, 0, opt)
    monitorlean.write_launch(c_ok, str(ll), d_ok, [(0, 0, 0)], 200_000, 0, opt)
    reqs = [
        {"case": str(c_oob)},
        {"case": str(c_ok)},
        {"case_a": str(c_ok), "case_b": str(c_ok)},
    ]
    r = subprocess.run(
        [drtest],
        input="\n".join(json.dumps(x) for x in reqs) + "\n",
        capture_output=True, text=True, check=True,
        timeout=120,
    )
    rows = [json.loads(line) for line in r.stdout.splitlines() if line.strip()]
    assert len(rows) == 3, rows
    assert rows[0]["status"] == "findings" and any(f["kind"] == "oob-write" for f in rows[0]["findings"])
    assert rows[1]["status"] == "clean" and rows[1]["n_findings"] == 0
    assert rows[2]["status"] == "agree" and rows[2]["diff_buffers"] == []

    # AirSmith megakernel packs multiple programs cleanly into one Metal source
    progs = [airsmith.generate(seed=100 + i) for i in range(3)]
    mega_src, names = airsmith.megakernel_source(progs)
    assert names == ["k_0", "k_1", "k_2"] and all(f"kernel void {n}(" in mega_src for n in names)
    res = airsmith.check_batch_megakernel(progs[:2], tmp_path / "mega")
    assert len(res) == 2 and all(x.get("ok") or not x.get("findings") for x in res), res


# --------------------------------------------------------------------------- V59a / V59c: fused_dag Lean kDag & Observed

def test_fused_dag_bf16_exact_int_bound_and_lean_kdag():
    # V59a-int: 8-node exact-int bf16 inputs stay within bf16's exact integer limit (256)
    dag_int = fused_dag.generate_dag(seed=7, n_inputs=2, n_nodes=8, shape=(8,), exact_int=True)
    xs = fused_dag.make_inputs(dag_int, dtype="bfloat16", seed=7)
    refs = fused_dag.eval_numpy(dag_int, xs)
    for r in refs:
        assert float(np.max(np.abs(r))) <= fused_dag.EXACT_INT_LIMITS["bfloat16"]

    # Clean exact-int case -> ok
    ok = fused_dag.judge_dag_lean(dag_int, "bfloat16", xs, refs, refs, refs, lib="mlx")
    assert ok["status"] == "ok"

    # Injected error on compiled output while eager matches ref -> Lean kDag confirmed
    bad_c = [a.copy() for a in refs]
    bad_c[0][0] += 8.0
    mism = fused_dag.judge_dag_lean(dag_int, "bfloat16", xs, bad_c, refs, refs, lib="mlx")
    assert mism["status"] == "mismatch"
    assert mism["fuzzcheck"] == "confirmed"
    assert mism["eager"] == "within"

    # V59a-float: float DAG with sqrt_pos & mul decided by Lean kDag
    dag_f = fused_dag.generate_dag(seed=11, n_inputs=2, n_nodes=6, shape=(8,), exact_int=False)
    xs_f = fused_dag.make_inputs(dag_f, dtype="float32", seed=11)
    refs_f = fused_dag.eval_numpy(dag_f, xs_f)
    assert fused_dag.judge_dag_lean(dag_f, "float32", xs_f, refs_f, refs_f, refs_f, lib="torch")["status"] == "ok"
    bad_f = [a.copy() for a in refs_f]
    bad_f[0][0] += 5.0
    mism_f = fused_dag.judge_dag_lean(dag_f, "float32", xs_f, bad_f, refs_f, refs_f, lib="torch")
    assert mism_f["status"] == "mismatch" and mism_f["fuzzcheck"] == "confirmed"

    # Direct Lean fuzzcheck wire check on kDag
    dag_s = "add:0:1;abs:2;where_gt0:0:3:1"
    line = (
        f"id=t1 op=mlx.fused_dag dt=float32 dag={dag_s} out=4 exact=1 "
        f"x={fuzzwire.hx(2.0)},{fuzzwire.hx(3.0)} "
        f"gpu={fuzzwire.hx(99.0)} cpu={fuzzwire.hx(5.0)} ref={fuzzwire.hx(5.0)}"
    )
    ans = fuzzwire.run([line])[0]
    assert ans["verdict"] == "confirmed" and ans["cpu"] == "within"


def test_observed_fused_dag_rule():
    good = {
        "specials": False,
        "fuzzcheck": "confirmed",
        "eager": "within",
        "reps": 3,
        "fresh": "REPRODUCED",
    }
    ok, detail = observed.decide("fused-dag", good)
    assert ok is True and "verified: verdictcheck fused-dag" in detail

    ok_bad, detail_bad = observed.decide("fused-dag", {**good, "eager": "confirmed"})
    assert ok_bad is False and "eager within" in detail_bad

    ok_bad2, detail_bad2 = observed.decide("fused-dag", {**good, "reps": 2})
    assert ok_bad2 is False and "3/3" in detail_bad2


# --------------------------------------------------------------------------- V62a: controllability data-dep priority

def test_controllability_prioritizes_data_dep_buffers():
    d = Dispatch(
        kernel="k_gather",
        grid=(8, 1, 1),
        threads_per_threadgroup=(8, 1, 1),
        buffers=[
            BufferBinding(index=0, length=64, buffer_id="b0", data=bytes(64), data_valid=True),
            BufferBinding(index=1, length=64, buffer_id="b1", data=bytes(64), data_valid=True),
            BufferBinding(index=2, length=64, buffer_id="b2", data=bytes(64), data_valid=True),
        ],
    )
    f = Finding(
        kind="oob-read", tier=DEFINITE, kernel="k_gather",
        message="OOB on buffer(0)", line=10,
        thread=((0, 0, 0), (0, 0, 0)), address="device buffer(0) offset 64",
    )
    # Without data_dep, buffer(1) precedes buffer(2) (smaller index, same size, non-faulting)
    p_plain = controllability._candidate_probes(d, f, max_probes=8)
    assert p_plain[0][:2] == ("buffer", 1)
    # With data_dep=(2,), buffer(2) is probed FIRST
    p_dep = controllability._candidate_probes(d, f, max_probes=8, data_dep=(2,))
    assert p_dep[0][:2] == ("buffer", 2)


# --------------------------------------------------------------------------- V63b / V63c / V63d: UX polish

def test_explain_parser_accepts_preview_flag():
    p = cli_parser.build_parser()
    args = p.parse_args(["explain", "rec.jsonl", "--seq", "0", "--preview"])
    assert args.preview is True


@pytest.mark.toolchain
def test_kernel_batch_findings_v1_schema(tmp_path: Path, capsys):
    schema = json.loads((REPO / "docs/schema/findings-v1.json").read_text(encoding="utf-8"))
    buggy_src = (
        "#include <metal_stdlib>\nusing namespace metal;\n"
        "kernel void k_bug(device const float *a [[buffer(0)]], device float *b [[buffer(1)]],\n"
        "                  uint i [[thread_position_in_grid]]) { b[i] = a[i + 1]; }\n"
    )
    batch_file = tmp_path / "specs.jsonl"
    batch_file.write_text(
        json.dumps({"source": buggy_src, "kernel": "k_bug", "grid": [8], "threadgroup": [8],
                    "buffers": ["a=8:float32:arange", "b=8:float32:0"]}) + "\n",
        encoding="utf-8",
    )
    capsys.readouterr()
    rc = cli.main(["kernel", "--batch", str(batch_file), "--no-gpu", "--findings-v1", "--json", "-"])
    assert rc == 1
    doc = json.loads(capsys.readouterr().out)
    assert doc["schema"] == "airlean-findings" and doc["schema_version"] == 1
    assert len(doc["findings"]) >= 1 and doc["findings"][0]["kind"] == "oob-read"
    jsonschema.validate(doc, schema)


def test_prove_decode_buffer_hex_and_render():
    f32_hex = struct.pack("<2f", 1.5, -2.25).hex()
    vals, trunc = prove.decode_buffer_hex(f32_hex, "f32")
    assert vals == [1.5, -2.25] and trunc is False

    # bf16 1.0 = 0x3f80 (little-endian bytes 80 3f)
    bf16_hex = bytes([0x80, 0x3F, 0x00, 0xC0]).hex()
    bvals, _ = prove.decode_buffer_hex(bf16_hex, "bf16")
    assert bvals == [1.0, -2.0]

    i32_hex = struct.pack("<2i", -7, 42).hex()
    r = {
        "status": "refuted",
        "kernel": "k_test",
        "counterexample": {
            "kind": "wrong result",
            "failed": ["out[0] == 0"],
            "origin": "sat",
            "inputs": {"a": {"slot": 0, "type": "i32", "hex": i32_hex}},
            "outputs": {"out": {"slot": 1, "type": "f32", "hex": f32_hex}},
        },
    }
    txt = prove.render("k.metal", "k.spec", r)
    assert "[-7, 42]" in txt
    assert "output out (f32):" in txt and "[1.5, -2.25]" in txt
