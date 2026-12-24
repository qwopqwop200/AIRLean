"""Differential tests for pure Lean 4 `.metallib` & LLVM Bitcode bitstream parsers.

Covers:
- `lean/AIRLean/IR/Metallib.lean` (MTLB container, tag stream, bitcode slicing, SHA-256)
- `lean/AIRLean/IR/Bitcode.lean` (raw `BC\\xC0\\xDE` and wrapped `0x0B17C0DE` bitstreams)
- `lean/Cmd/MetallibParse.lean` (JSON CLI entrypoint)

Differentially cross-checks function names, kinds (`TYPE`), bitcode offsets/sizes, and
SHA-256 digests against `airlean.air.compile.list_metallib_functions` and Python `hashlib`
on real `.air` and `.metallib` binaries compiled by Apple's `xcrun metal` / `xcrun metallib`.
"""
from __future__ import annotations

import hashlib
import json
import os
import re
import shutil
import struct
import subprocess
import sys
from pathlib import Path

import pytest

from airlean.air.compile import list_metallib_functions

pytestmark = pytest.mark.lean

REPO_ROOT = Path(__file__).resolve().parents[2]
LEAN_DIR = REPO_ROOT / "lean"

MULTI_KERNEL_MSL = """
#include <metal_stdlib>
using namespace metal;

struct LoopParams {
    float alpha;
    uint count;
};

kernel void vec_add(
    device const float* a [[buffer(0)]],
    device const float* b [[buffer(1)]],
    device float* c [[buffer(2)]],
    uint gid [[thread_position_in_grid]]) {
    c[gid] = a[gid] + b[gid];
}

kernel void scale_bias(
    device float* x [[buffer(0)]],
    constant float& s [[buffer(1)]],
    uint gid [[thread_position_in_grid]]) {
    x[gid] = x[gid] * s + 1.0f;
}

kernel void reduce_loop(
    device const float* inp [[buffer(0)]],
    device float* out [[buffer(1)]],
    constant LoopParams& params [[buffer(2)]],
    uint lid [[thread_position_in_threadgroup]],
    uint gid [[thread_position_in_grid]]) {
    threadgroup float scratch[64];
    float acc = 0.0f;
    for (uint i = 0; i < params.count; ++i) {
        acc += inp[gid + i] * params.alpha;
    }
    scratch[lid & 63u] = acc;
    threadgroup_barrier(mem_flags::mem_threadgroup);
    out[gid] = scratch[lid & 63u];
}

vertex float4 simple_vert(uint vid [[vertex_id]]) {
    return float4(float(vid), 0.0f, 0.0f, 1.0f);
}

fragment float4 simple_frag() {
    return float4(1.0f, 0.0f, 0.0f, 1.0f);
}

[[visible]] float helper_double(float x) {
    return x * 2.0f;
}

[[intersection(triangle)]] bool simple_inter() {
    return true;
}
"""


def _has_metal_toolchain() -> bool:
    if sys.platform != "darwin" or shutil.which("xcrun") is None:
        return False
    try:
        r = subprocess.run(
            ["xcrun", "-sdk", "macosx", "--find", "metal"],
            capture_output=True,
            text=True,
            timeout=15,
        )
        return r.returncode == 0
    except (OSError, subprocess.TimeoutExpired):
        return False


def _has_lake() -> bool:
    return shutil.which("lake") is not None


@pytest.fixture(scope="module")
def metallibparse_runner(tmp_path_factory: pytest.TempPathFactory):
    """Return a callable `run(path) -> (returncode, parsed_json)` invoking `Cmd/MetallibParse.lean`.

    Uses the compiled `airlean-bin metallibparse` subcommand when wired and available;
    otherwise compiles the three Lean modules into an isolated scratch directory and runs
    `lean --run` directly without modifying `lean/.lake/build`.
    """
    airlean_bin = LEAN_DIR / ".lake" / "build" / "bin" / "airlean-bin"
    if airlean_bin.is_file():
        probe = subprocess.run(
            [str(airlean_bin), "metallibparse", "--help"],
            capture_output=True,
            text=True,
            timeout=30,
        )
        if probe.returncode == 0:
            def _run_bin(path: Path) -> tuple[int, dict]:
                r = subprocess.run(
                    [str(airlean_bin), "metallibparse", str(path)],
                    capture_output=True,
                    text=True,
                    timeout=60,
                )
                return r.returncode, json.loads(r.stdout.strip())
            return _run_bin

    if not _has_lake():
        pytest.skip("lake is not installed")

    lean_bin = subprocess.run(
        ["lake", "env", "which", "lean"],
        cwd=LEAN_DIR,
        capture_output=True,
        text=True,
        check=True,
        timeout=30,
    ).stdout.strip()
    base_lean_path = subprocess.run(
        ["lake", "env", "printenv", "LEAN_PATH"],
        cwd=LEAN_DIR,
        capture_output=True,
        text=True,
        check=True,
        timeout=30,
    ).stdout.strip()

    scratch = tmp_path_factory.mktemp("lean_metallib_olean")
    (scratch / "AIRLean" / "IR").mkdir(parents=True)
    (scratch / "AIRLean" / "Rec").mkdir(parents=True)
    (scratch / "Cmd").mkdir(parents=True)

    env = dict(os.environ)
    env["LEAN_PATH"] = f"{scratch}:{base_lean_path}"

    # Reuse prebuilt Sha256.olean if present; otherwise build it into scratch.
    built_sha = LEAN_DIR / ".lake" / "build" / "lib" / "lean" / "AIRLean" / "Rec" / "Sha256.olean"
    if built_sha.is_file():
        os.symlink(built_sha, scratch / "AIRLean" / "Rec" / "Sha256.olean")
    else:
        subprocess.run(
            [lean_bin, "-DautoImplicit=false", "-o", str(scratch / "AIRLean" / "Rec" / "Sha256.olean"),
             str(LEAN_DIR / "AIRLean" / "Rec" / "Sha256.lean")],
            cwd=LEAN_DIR,
            env=env,
            check=True,
            timeout=60,
        )

    for rel, out_rel in (
        ("AIRLean/IR/Metallib.lean", "AIRLean/IR/Metallib.olean"),
        ("AIRLean/IR/Bitcode.lean", "AIRLean/IR/Bitcode.olean"),
        ("Cmd/MetallibParse.lean", "Cmd/MetallibParse.olean"),
    ):
        subprocess.run(
            [lean_bin, "-DautoImplicit=false", "-o", str(scratch / out_rel), str(LEAN_DIR / rel)],
            cwd=LEAN_DIR,
            env=env,
            check=True,
            timeout=120,
        )

    driver = scratch / "driver.lean"
    driver.write_text(
        "import Cmd.MetallibParse\n"
        "def main (args : List String) : IO UInt32 := AIRLean.Cmd.MetallibParse.main args\n",
        encoding="utf-8",
    )

    def _run_lean(path: Path) -> tuple[int, dict]:
        r = subprocess.run(
            [lean_bin, "--run", str(driver), str(path)],
            cwd=LEAN_DIR,
            env=env,
            capture_output=True,
            text=True,
            timeout=60,
        )
        assert r.stdout.strip(), f"empty stdout (rc={r.returncode}, stderr={r.stderr})"
        return r.returncode, json.loads(r.stdout.strip())

    return _run_lean


@pytest.fixture(scope="module")
def compiled_metal_artifacts(tmp_path_factory: pytest.TempPathFactory) -> dict[str, Path]:
    if not _has_metal_toolchain():
        pytest.skip("Apple Metal toolchain (xcrun metal / metallib) not available")
    td = tmp_path_factory.mktemp("metal_artifacts")
    msl = td / "kernels.metal"
    air = td / "kernels.air"
    mlib = td / "kernels.metallib"
    raw_bc = td / "kernels_raw.bc"
    msl.write_text(MULTI_KERNEL_MSL, encoding="utf-8")
    subprocess.run(
        ["xcrun", "-sdk", "macosx", "metal", "-c", str(msl), "-o", str(air)],
        check=True,
        capture_output=True,
        text=True,
        timeout=60,
    )
    subprocess.run(
        ["xcrun", "-sdk", "macosx", "metallib", str(air), "-o", str(mlib)],
        check=True,
        capture_output=True,
        text=True,
        timeout=60,
    )
    # Extract unwrapped raw BC\xC0\xDE payload from the 20-byte Darwin wrapper of kernels.air.
    air_bytes = air.read_bytes()
    assert air_bytes[:4] == b"\xde\xc0\x17\x0b"
    _magic, _ver, off, sz, _cpu = struct.unpack_from("<IIIII", air_bytes, 0)
    inner = air_bytes[off : off + sz]
    assert inner[:4] == b"BC\xc0\xde"
    raw_bc.write_bytes(inner)
    return {"msl": msl, "air": air, "metallib": mlib, "raw_bc": raw_bc}


def test_metallib_differential_crosscheck(metallibparse_runner, compiled_metal_artifacts):
    """Differentially cross-check Lean Metallib+Bitcode against `list_metallib_functions`."""
    mlib = compiled_metal_artifacts["metallib"]
    mlib_bytes = mlib.read_bytes()

    py_funcs = list_metallib_functions(mlib)
    rc, lean_out = metallibparse_runner(mlib)

    assert rc == 0, f"Lean metallibparse failed: {lean_out}"
    assert lean_out["ok"] is True
    assert lean_out["format"] == "metallib"
    assert lean_out["magic"] == "MTLB"
    assert lean_out["file_size"] == len(mlib_bytes)
    assert lean_out["unique_names"] is True
    assert lean_out["all_hashes_verified"] is True

    lean_funcs = lean_out["functions"]
    assert [f["name"] for f in lean_funcs] == list(py_funcs.keys())

    expected_kinds = {
        "vec_add": "kernel",
        "scale_bias": "kernel",
        "reduce_loop": "kernel",
        "simple_vert": "vertex",
        "simple_frag": "fragment",
        "helper_double": "visible",
        "simple_inter": "intersection",
    }
    assert set(expected_kinds.keys()) == set(py_funcs.keys())

    for lf in lean_funcs:
        name = lf["name"]
        pf = py_funcs[name]
        assert lf["raw_type"] == pf.type
        assert lf["kind"] == expected_kinds[name]
        assert lf["bc_offset"] == pf.bitcode_offset
        assert lf["bc_size"] == pf.bitcode_size
        assert lf["bc_offset"] + lf["bc_size"] <= len(mlib_bytes)

        expected_sha = hashlib.sha256(
            mlib_bytes[pf.bitcode_offset : pf.bitcode_offset + pf.bitcode_size]
        ).hexdigest()
        assert lf["sha256"] == expected_sha
        assert lf["hash_verified"] is True

        # Bitstream metadata checks on every kernel slice
        assert lf["triple"].startswith("air64"), f"unexpected triple for {name}: {lf['triple']!r}"
        assert "e-p:64:64:64" in lf["datalayout"]
        assert lf["num_types"] > 0
        assert lf["num_functions"] >= 1
        assert lf["num_function_blocks"] >= 1
        assert lf["num_basic_blocks"] >= 1
        assert lf["num_inst_records"] >= 1
        assert lf["num_records"] > 0
        assert name in lf["symbols"]

        if name == "reduce_loop":
            assert lf["num_basic_blocks"] >= 2
            assert lf["num_inst_records"] >= 10


def test_air_wrapped_and_raw_bitcode(metallibparse_runner, compiled_metal_artifacts):
    """Verify Lean Bitcode.decode agrees on both 0x0B17C0DE-wrapped `.air` and raw `BC\\xC0\\xDE`."""
    air = compiled_metal_artifacts["air"]
    raw_bc = compiled_metal_artifacts["raw_bc"]

    rc_wrap, out_wrap = metallibparse_runner(air)
    rc_raw, out_raw = metallibparse_runner(raw_bc)

    assert rc_wrap == 0 and out_wrap["ok"] is True
    assert rc_raw == 0 and out_raw["ok"] is True

    assert out_wrap["format"] == "bitcode"
    assert out_wrap["wrapped"] is True
    assert out_wrap["magic"] == "0x0B17C0DE"

    assert out_raw["format"] == "bitcode"
    assert out_raw["wrapped"] is False
    assert out_raw["magic"] == "BC_C0DE"

    assert out_wrap["version"] == out_raw["version"]
    assert len(out_wrap["functions"]) == len(out_raw["functions"])

    wrap_f0 = out_wrap["functions"][0]
    raw_f0 = out_raw["functions"][0]
    assert wrap_f0["triple"] == raw_f0["triple"]
    assert wrap_f0["datalayout"] == raw_f0["datalayout"]
    assert wrap_f0["num_types"] == raw_f0["num_types"]
    assert wrap_f0["num_functions"] == raw_f0["num_functions"]
    assert wrap_f0["num_function_blocks"] == raw_f0["num_function_blocks"]
    assert wrap_f0["num_records"] == raw_f0["num_records"]
    assert wrap_f0["symbols"] == raw_f0["symbols"]

    assert wrap_f0["sha256"] == hashlib.sha256(air.read_bytes()).hexdigest()
    assert raw_f0["sha256"] == hashlib.sha256(raw_bc.read_bytes()).hexdigest()

    for expected_fn in ("vec_add", "scale_bias", "reduce_loop", "simple_vert", "simple_frag", "helper_double"):
        assert expected_fn in wrap_f0["symbols"]


def test_malformed_inputs_rejected(metallibparse_runner, tmp_path: Path):
    """Malformed `.metallib` and bitcode inputs must fail cleanly without crashing."""
    cases = {
        "bad_magic.bin": b"NOPE" * 32,
        "short_mtlb.metallib": b"MTLB" + b"\x00" * 20,
        "oob_fl_mtlb.metallib": (
            b"MTLB"
            + b"\x00" * 12
            + struct.pack("<QQQQQQQQQ", 0x58, 0x58, 99999, 0x58, 0, 0x58, 0, 0x58, 0)
        ),
        "truncated_raw.bc": b"BC\xc0\xde\x21\x0c\x00\x00",
        "oob_wrapper.air": struct.pack("<IIIII", 0x0B17C0DE, 0, 20, 4096, 0),
        "bad_inner_wrapper.air": struct.pack("<IIIII", 0x0B17C0DE, 0, 20, 8, 0) + b"NOT_BC00",
    }
    for fname, payload in cases.items():
        p = tmp_path / fname
        p.write_bytes(payload)
        rc, out = metallibparse_runner(p)
        assert rc != 0, f"expected failure for {fname}, got {out}"
        assert out["ok"] is False
        assert out.get("error")


def test_new_lean_files_have_no_partial_def():
    """Ensure zero `partial def` declarations in the new Lean modules."""
    for rel in (
        "AIRLean/IR/Metallib.lean",
        "AIRLean/IR/Bitcode.lean",
        "Cmd/MetallibParse.lean",
    ):
        text = (LEAN_DIR / rel).read_text(encoding="utf-8")
        # Strip block and line comments before scanning code.
        code = re.sub(r"/-.*?-/", "", text, flags=re.S)
        code = re.sub(r"--[^\n]*", "", code)
        assert not re.search(r"\bpartial\s+def\b", code), f"found partial def in {rel}"
