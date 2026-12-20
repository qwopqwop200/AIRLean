"""Cross-threadgroup order/grid independence, solver performance, and CLI/cert hardening.

Covers proved + refuted/rejected pairs across:
1. `Symb.Prog.withDivFacts` in Prove: 64-bit resample index `(ulong)gid * n / m` proved inbounds.
2. Parallel per-goal CaDiCaL slicing (`proveOKSliced`, `--slice`/`--no-slice`, `--jobs`),
 including sliced `--cert` / `--check-cert` roundtrip and tamper rejection.
3. Path feasibility pruning on nested repeated guards (12 nested guards = 4096 naive paths > 512).
4. Metal function constants (`--fc INDEX=HEX`) and preprocessor defines (`-D NAME=VAL`).
5. Manifest-bound certificates (`manifest.json` binding spec, AIR, source, `-D`, `--fc`, options).
6. CLI integration (`airlean prove -D... --fc... --jobs... --slice --cert/--check-cert`).
7. Multi-threadgroup cross-race rejection vs clean multi-threadgroup with barrier proved.
"""
from __future__ import annotations

import json
import shutil
import subprocess
import sys
from pathlib import Path

import pytest

from airlean.checks import prove

pytestmark = [pytest.mark.lean, pytest.mark.toolchain]


@pytest.fixture(scope="module", autouse=True)
def built():
    prove.require()


def _spec(tmp_path: Path, name: str, text: str) -> Path:
    p = tmp_path / f"{name}.spec"
    p.write_text(text)
    return p


def _metal(tmp_path: Path, name: str, text: str) -> Path:
    p = tmp_path / f"{name}.metal"
    p.write_text(text)
    return p


# ---------------------------------------------------------------------------
# 1. `withDivFacts` in Prove: 64-bit resample index
# ---------------------------------------------------------------------------

def test_with_div_facts_resample_proved_and_refuted(tmp_path):
    src = _metal(
        tmp_path,
        "resample",
        """
#include <metal_stdlib>
using namespace metal;

kernel void resample_u32(
    device const uint *src [[buffer(0)]],
    device uint *dst [[buffer(1)]],
    constant uint &n [[buffer(2)]],
    constant uint &m [[buffer(3)]],
    uint gid [[thread_position_in_grid]])
{
    if (gid < m) {
        ulong idx = ((ulong)gid * (ulong)n) / (ulong)m;
        dst[gid] = src[idx];
    }
}
""",
    )
    spec_ok = _spec(
        tmp_path,
        "resample_ok",
        "\n".join([
            "kernel resample_u32",
            "grid 4",
            "threadgroup 4",
            "buffer 0 src u32[4]",
            "buffer 1 dst u32[4]",
            "buffer 2 n u32",
            "buffer 3 m u32",
            "require n > 0 && n <= 4",
            "require m > 0 && m <= 4",
            "ensure for i in 0..4: dst[i] == (i < m ? src[(u64(i) * u64(n)) / u64(m)] : old(dst[i]))",
        ]) + "\n",
    )
    r = prove.prove(src, spec_ok, timeout=30)
    assert r["status"] == "proved", r

    # Buggy spec: drop `n <= 4` so `n = 8` reads out of bounds.
    spec_bad = _spec(
        tmp_path,
        "resample_bad",
        "\n".join([
            "kernel resample_u32",
            "grid 4",
            "threadgroup 4",
            "buffer 0 src u32[4]",
            "buffer 1 dst u32[4]",
            "buffer 2 n u32",
            "buffer 3 m u32",
            "require n > 0 && n <= 8",
            "require m > 0 && m <= 4",
            "ensure for i in 0..4: dst[i] == (i < m ? src[(u64(i) * u64(n)) / u64(m)] : old(dst[i]))",
        ]) + "\n",
    )
    r_bad = prove.prove(src, spec_bad, timeout=30)
    assert r_bad["status"] == "refuted", r_bad


# ---------------------------------------------------------------------------
# 2. Parallel per-goal slicing (`--slice`, `--no-slice`, `--jobs`) + certs
# ---------------------------------------------------------------------------

def test_sliced_vs_single_mode_and_cert_roundtrip(tmp_path):
    src = _metal(
        tmp_path,
        "add_multi",
        """
#include <metal_stdlib>
using namespace metal;

kernel void add_multi(
    device const uint *a [[buffer(0)]],
    device const uint *b [[buffer(1)]],
    device uint *out [[buffer(2)]],
    uint gid [[thread_position_in_grid]])
{
    out[gid] = a[gid] + b[gid] + 1u;
}
""",
    )
    spec_ok = _spec(
        tmp_path,
        "add_multi_ok",
        "\n".join([
            "kernel add_multi",
            "grid 8",
            "threadgroup 4",
            "buffer 0 a u32[8]",
            "buffer 1 b u32[8]",
            "buffer 2 out u32[8]",
            *[f"ensure out[{i}] == a[{i}] + b[{i}] + 1" for i in range(8)],
        ]) + "\n",
    )
    # Sliced mode with 4 parallel workers
    cert_sliced = tmp_path / "cert_sliced"
    r_sliced = prove.prove(src, spec_ok, cert=cert_sliced, jobs=4, slice_goals=True)
    assert r_sliced["status"] == "proved", r_sliced
    assert r_sliced["mode"] == "sliced", r_sliced
    assert r_sliced["slices"] >= 8, r_sliced
    assert (cert_sliced / "manifest.json").exists()
    assert (cert_sliced / "slices" / "0.lrat").exists()

    # Check sliced certificate succeeds
    r_chk = prove.prove(src, spec_ok, check_cert=cert_sliced, jobs=2, slice_goals=True)
    assert r_chk["status"] == "proved", r_chk

    # Single monolithic mode
    cert_single = tmp_path / "cert_single"
    r_single = prove.prove(src, spec_ok, cert=cert_single, slice_goals=False)
    assert r_single["status"] == "proved", r_single
    assert r_single["mode"] == "single", r_single
    assert (cert_single / "formula.cnf").exists()
    assert (cert_single / "proof.lrat").exists()
    assert (cert_single / "manifest.json").exists()

    r_chk_single = prove.prove(src, spec_ok, check_cert=cert_single)
    assert r_chk_single["status"] == "proved", r_chk_single

    # Tamper one sliced LRAT proof -> must reject
    tampered = tmp_path / "cert_sliced_tampered"
    shutil.copytree(cert_sliced, tampered)
    (tampered / "slices" / "0.lrat").write_bytes(b"corrupted-lrat")
    r_tamper = prove.prove(src, spec_ok, check_cert=tampered, slice_goals=True)
    assert r_tamper["status"] == "unknown", r_tamper
    assert "rejected" in r_tamper["reason"].lower(), r_tamper

    # Refuted in sliced mode
    spec_bad = _spec(
        tmp_path,
        "add_multi_bad",
        "\n".join([
            "kernel add_multi",
            "grid 8",
            "threadgroup 4",
            "buffer 0 a u32[8]",
            "buffer 1 b u32[8]",
            "buffer 2 out u32[8]",
            "ensure for i in 0..8: out[i] == a[i] + b[i]",
        ]) + "\n",
    )
    r_ref = prove.prove(src, spec_bad, jobs=4, slice_goals=True)
    assert r_ref["status"] == "refuted", r_ref


# ---------------------------------------------------------------------------
# 3. Path feasibility pruning on repeated guards (> 512 naive paths)
# ---------------------------------------------------------------------------

def test_path_pruning_avoids_exponential_blowup(tmp_path):
    # 12 repeated checks of `a[tid] < 10` on opaque memory/volatile-like chain
    # would fork 2^12 = 4096 paths (> 512 limit) without path feasibility pruning.
    # Use distinct observable increments across a symbolic guard to keep branches in AIR.
    src = _metal(
        tmp_path,
        "prune_guards",
        """
#include <metal_stdlib>
using namespace metal;

kernel void repeated_guards(
    device const uint *a [[buffer(0)]],
    device uint *out [[buffer(1)]],
    uint tid [[thread_position_in_grid]])
{
    uint x = a[tid];
    uint acc = 0;
    if (x < 10u) { acc += 1u; } else { acc += 2u; }
    if (x < 10u) { acc += 3u; } else { acc += 4u; }
    if (x < 10u) { acc += 5u; } else { acc += 6u; }
    if (x < 10u) { acc += 7u; } else { acc += 8u; }
    if (x < 10u) { acc += 9u; } else { acc += 10u; }
    if (x < 10u) { acc += 11u; } else { acc += 12u; }
    if (x < 10u) { acc += 13u; } else { acc += 14u; }
    if (x < 10u) { acc += 15u; } else { acc += 16u; }
    if (x < 10u) { acc += 17u; } else { acc += 18u; }
    if (x < 10u) { acc += 19u; } else { acc += 20u; }
    if (x < 10u) { acc += 21u; } else { acc += 22u; }
    if (x < 10u) { acc += 23u; } else { acc += 24u; }
    out[tid] = acc;
}
""",
    )
    # Sum of odds 1+3+...+23 = 144; sum of evens 2+4+...+24 = 156.
    spec_ok = _spec(
        tmp_path,
        "prune_ok",
        "\n".join([
            "kernel repeated_guards",
            "grid 2",
            "threadgroup 2",
            "buffer 0 a u32[2]",
            "buffer 1 out u32[2]",
            "ensure for i in 0..2: out[i] == (a[i] < 10 ? 144 : 156)",
        ]) + "\n",
    )
    r = prove.prove(src, spec_ok)
    assert r["status"] == "proved", r

    spec_bad = _spec(
        tmp_path,
        "prune_bad",
        "\n".join([
            "kernel repeated_guards",
            "grid 2",
            "threadgroup 2",
            "buffer 0 a u32[2]",
            "buffer 1 out u32[2]",
            "ensure for i in 0..2: out[i] == (a[i] < 10 ? 144 : 155)",
        ]) + "\n",
    )
    r_bad = prove.prove(src, spec_bad)
    assert r_bad["status"] == "refuted", r_bad

    # Also test a hand-crafted AIR .ll with 12 explicit conditional `br i1 %c` blocks
    # (guaranteed not folded by clang) so pruning is exercised directly at the IR level!
    blocks = []
    for k in range(12):
        blocks.append(f"""
b{k}:
  %v{k} = phi i32 [ {"0" if k == 0 else f"%m{k - 1}"} , %{"entry" if k == 0 else f"j{k - 1}"} ]
  br i1 %c, label %t{k}, label %f{k}
t{k}:
  %tv{k} = add i32 %v{k}, 1
  br label %j{k}
f{k}:
  %fv{k} = add i32 %v{k}, 2
  br label %j{k}
j{k}:
  %m{k} = phi i32 [ %tv{k}, %t{k} ], [ %fv{k}, %f{k} ]
  br label %{"done" if k == 11 else f"b{k + 1}"}
""")
    ll_path = tmp_path / "explicit_12_branches.ll"
    ll_path.write_text(f"""
define void @branch12(i32 addrspace(1)* %a, i32 addrspace(1)* %out, i32 %tid) #0 {{
entry:
  %idx = zext i32 %tid to i64
  %pa = getelementptr inbounds i32, i32 addrspace(1)* %a, i64 %idx
  %x = load i32, i32 addrspace(1)* %pa, align 4
  %c = icmp ult i32 %x, 10
  br label %b0
{"".join(blocks)}
done:
  %po = getelementptr inbounds i32, i32 addrspace(1)* %out, i64 %idx
  store i32 %m11, i32 addrspace(1)* %po, align 4
  ret void
}}
!air.kernel = !{{!0}}
!0 = !{{void (i32 addrspace(1)*, i32 addrspace(1)*, i32)* @branch12, !1, !2}}
!1 = !{{}}
!2 = !{{!3, !4, !5}}
!3 = !{{i32 0, !"air.buffer", !"air.location_index", i32 0, i32 1, !"air.read", !"air.address_space", i32 1, !"air.arg_type_size", i32 4, !"air.arg_type_align_size", i32 4}}
!4 = !{{i32 1, !"air.buffer", !"air.location_index", i32 1, i32 1, !"air.write", !"air.address_space", i32 1, !"air.arg_type_size", i32 4, !"air.arg_type_align_size", i32 4}}
!5 = !{{i32 2, !"air.thread_position_in_grid", !"air.arg_type_name", !"uint"}}
""")
    spec_ll = _spec(
        tmp_path,
        "branch12_ok",
        "\n".join([
            "kernel branch12",
            "grid 2",
            "threadgroup 2",
            "buffer 0 a u32[2]",
            "buffer 1 out u32[2]",
            "ensure for i in 0..2: out[i] == (a[i] < 10 ? 12 : 24)",
        ]) + "\n",
    )
    r_ll = prove.prove(ll_path, spec_ll)
    assert r_ll["status"] == "proved", r_ll


# ---------------------------------------------------------------------------
# 4. Metal function constants (`--fc`) and preprocessor defines (`-D`)
# ---------------------------------------------------------------------------

def test_function_constants_and_defines(tmp_path):
    src = _metal(
        tmp_path,
        "fc_and_def",
        """
#include <metal_stdlib>
using namespace metal;

#ifndef BIAS
#define BIAS 0u
#endif

constant bool USE_SCALE [[function_constant(0)]];
constant uint SCALE [[function_constant(1)]];

kernel void fc_scale(
    device const uint *a [[buffer(0)]],
    device uint *out [[buffer(1)]],
    uint tid [[thread_position_in_grid]])
{
    uint v = a[tid] + (uint)BIAS;
    if (USE_SCALE) {
        v = v * SCALE;
    }
    out[tid] = v;
}
""",
    )
    # USE_SCALE = true (01), SCALE = 3 (03000000 LE), BIAS = 5
    spec_on = _spec(
        tmp_path,
        "fc_on",
        "\n".join([
            "kernel fc_scale",
            "grid 4",
            "threadgroup 4",
            "buffer 0 a u32[4]",
            "buffer 1 out u32[4]",
            "ensure for i in 0..4: out[i] == (a[i] + 5) * 3",
        ]) + "\n",
    )
    r_on = prove.prove(
        src,
        spec_on,
        defines=["BIAS=5"],
        fcs=["0=bool:true", "1=uint32:3"],
    )
    assert r_on["status"] == "proved", r_on

    # USE_SCALE = false, SCALE = 3 (unused), BIAS = 5 -> out = a + 5
    spec_off = _spec(
        tmp_path,
        "fc_off",
        "\n".join([
            "kernel fc_scale",
            "grid 4",
            "threadgroup 4",
            "buffer 0 a u32[4]",
            "buffer 1 out u32[4]",
            "ensure for i in 0..4: out[i] == a[i] + 5",
        ]) + "\n",
    )
    r_off = prove.prove(
        src,
        spec_off,
        defines=["BIAS=5"],
        fcs=["0=bool:false", "1=uint32:3"],
    )
    assert r_off["status"] == "proved", r_off

    # Wrong spec with USE_SCALE=true -> refuted
    r_wrong = prove.prove(
        src,
        spec_off,
        defines=["BIAS=5"],
        fcs=["0=bool:true", "1=uint32:3"],
    )
    assert r_wrong["status"] == "refuted", r_wrong

    # Missing required --fc -> error with actionable message mentioning --fc
    r_missing = prove.prove(src, spec_on, defines=["BIAS=5"])
    assert r_missing["status"] == "error", r_missing
    assert "--fc" in r_missing["reason"], r_missing


# ---------------------------------------------------------------------------
# 5. Manifest-bound `--cert` / `--check-cert` provenance enforcement
# ---------------------------------------------------------------------------

def test_cert_manifest_rejects_mismatched_inputs(tmp_path):
    src = _metal(
        tmp_path,
        "cert_k",
        """
#include <metal_stdlib>
using namespace metal;

#ifndef KVAL
#define KVAL 1u
#endif

kernel void add_k(
    device const uint *a [[buffer(0)]],
    device uint *out [[buffer(1)]],
    uint tid [[thread_position_in_grid]])
{
    out[tid] = a[tid] * 2u + (uint)KVAL;
}
""",
    )
    spec = _spec(
        tmp_path,
        "cert_k",
        "\n".join([
            "kernel add_k",
            "grid 4",
            "threadgroup 4",
            "buffer 0 a u32[4]",
            "buffer 1 out u32[4]",
            "ensure for i in 0..4: out[i] == a[i] + a[i] + 2",
        ]) + "\n",
    )
    cert_dir = tmp_path / "cert_k_dir"
    r = prove.prove(src, spec, cert=cert_dir, defines=["KVAL=2"])
    assert r["status"] == "proved", r
    manifest = json.loads((cert_dir / "manifest.json").read_text())
    assert manifest["schema"] == "airlean.checks.prove.cert/v1"
    assert manifest["defines"] == {"KVAL": "2"}
    assert "spec_sha256" in manifest and "air_sha256" in manifest and "source_sha256" in manifest

    # Valid re-check with same inputs
    r_ok = prove.prove(src, spec, check_cert=cert_dir, defines=["KVAL=2"])
    assert r_ok["status"] == "proved", r_ok

    # Different -D define -> manifest rejected
    r_diff_def = prove.prove(src, spec, check_cert=cert_dir, defines=["KVAL=3"])
    assert r_diff_def["status"] == "unknown", r_diff_def
    assert "manifest rejected" in r_diff_def["reason"].lower(), r_diff_def

    # Modified spec -> manifest rejected
    spec2 = _spec(
        tmp_path,
        "cert_k2",
        spec.read_text() + "# extra comment changes sha256\n",
    )
    r_diff_spec = prove.prove(src, spec2, check_cert=cert_dir, defines=["KVAL=2"])
    assert r_diff_spec["status"] == "unknown", r_diff_spec
    assert "spec_sha256" in r_diff_spec["reason"], r_diff_spec

    # Tampered proof.lrat -> manifest rejected before LRAT check
    tampered = tmp_path / "cert_k_tampered"
    shutil.copytree(cert_dir, tampered)
    (tampered / "proof.lrat").write_bytes(b"tampered")
    r_tamper = prove.prove(src, spec, check_cert=tampered, defines=["KVAL=2"])
    assert r_tamper["status"] == "unknown", r_tamper
    assert "artifact checksum" in r_tamper["reason"].lower(), r_tamper


# ---------------------------------------------------------------------------
# 6. CLI flags integration (`airlean prove -D ... --fc ... --jobs --slice --cert`)
# ---------------------------------------------------------------------------

def test_cli_flags_end_to_end(tmp_path):
    src = _metal(
        tmp_path,
        "cli_k",
        """
#include <metal_stdlib>
using namespace metal;

#ifndef OFF
#define OFF 0u
#endif

constant uint MUL [[function_constant(0)]];

kernel void cli_k(
    device const uint *a [[buffer(0)]],
    device uint *out [[buffer(1)]],
    uint tid [[thread_position_in_grid]])
{
    out[tid] = a[tid] * MUL + (uint)OFF;
}
""",
    )
    spec = _spec(
        tmp_path,
        "cli_k",
        "\n".join([
            "kernel cli_k",
            "grid 4",
            "threadgroup 4",
            "buffer 0 a u32[4]",
            "buffer 1 out u32[4]",
            "ensure for i in 0..4: out[i] == a[i] * 4 + 7",
        ]) + "\n",
    )
    cert_dir = tmp_path / "cli_cert"
    out_json = tmp_path / "cli_out.json"
    proc = subprocess.run(
        [
            sys.executable, "-m", "airlean", "prove",
            str(src), str(spec),
            "-D", "OFF=7",
            "--fc", "0=uint32:4",
            "--jobs", "2",
            "--slice",
            "--cert", str(cert_dir),
            "--json", str(out_json),
        ],
        capture_output=True,
        text=True,
        check=False,
        timeout=120,
    )
    assert proc.returncode == 0, proc.stdout + proc.stderr
    data = json.loads(out_json.read_text())
    assert data["status"] == "proved", data
    assert data["mode"] == "sliced", data

    # Now re-check certificate via CLI
    proc2 = subprocess.run(
        [
            sys.executable, "-m", "airlean", "prove",
            str(src), str(spec),
            "-D", "OFF=7",
            "--fc", "0=uint32:4",
            "--jobs", "2",
            "--slice",
            "--check-cert", str(cert_dir),
        ],
        capture_output=True,
        text=True,
        check=False,
        timeout=120,
    )
    assert proc2.returncode == 0, proc2.stdout + proc2.stderr
    assert "PROVED:" in proc2.stdout


# ---------------------------------------------------------------------------
# 7. Multi-threadgroup cross-race rejection & clean multi-TG barrier proved
# ---------------------------------------------------------------------------

def test_multi_tg_cross_race_rejected_and_disjoint_proved(tmp_path):
    src = _metal(
        tmp_path,
        "multi_tg",
        """
#include <metal_stdlib>
using namespace metal;

kernel void multi_tg_clean(
    device const uint *a [[buffer(0)]],
    device uint *out [[buffer(1)]],
    threadgroup uint *smem [[threadgroup(0)]],
    uint tid [[thread_position_in_threadgroup]],
    uint tgid [[threadgroup_position_in_grid]])
{
    uint base = tgid * 2u;
    smem[tid] = a[base + tid];
    threadgroup_barrier(mem_flags::mem_threadgroup);
    out[base + tid] = smem[1u - tid];
}

kernel void multi_tg_cross_race(
    device const uint *a [[buffer(0)]],
    device uint *out [[buffer(1)]],
    threadgroup uint *smem [[threadgroup(0)]],
    uint tid [[thread_position_in_threadgroup]],
    uint tgid [[threadgroup_position_in_grid]])
{
    smem[tid] = a[tgid * 2u + tid];
    threadgroup_barrier(mem_flags::mem_threadgroup);
    // Both threadgroups write to out[0] and out[1] -> inter-threadgroup data race!
    out[tid] = smem[1u - tid];
}
""",
    )
    spec_clean = _spec(
        tmp_path,
        "multi_tg_clean",
        "\n".join([
            "kernel multi_tg_clean",
            "grid 4",
            "threadgroup 2",
            "buffer 0 a u32[4]",
            "buffer 1 out u32[4]",
            "threadgroup_memory 0 8",
            "ensure out[0] == a[1]",
            "ensure out[1] == a[0]",
            "ensure out[2] == a[3]",
            "ensure out[3] == a[2]",
        ]) + "\n",
    )
    r_clean = prove.prove(src, spec_clean)
    assert r_clean["status"] == "proved", r_clean

    spec_race = _spec(
        tmp_path,
        "multi_tg_race",
        "\n".join([
            "kernel multi_tg_cross_race",
            "grid 4",
            "threadgroup 2",
            "buffer 0 a u32[4]",
            "buffer 1 out u32[4]",
            "threadgroup_memory 0 8",
            "ensure out[0] == a[3]",
            "ensure out[1] == a[2]",
        ]) + "\n",
    )
    r_race = prove.prove(src, spec_race)
    assert r_race["status"] == "unknown", r_race
    assert "threadgroup" in r_race["reason"].lower() or "race" in r_race["reason"].lower(), r_race
