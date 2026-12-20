"""Tests for native project recipes (`docs/custom-kernels.md` and `examples/native/`)."""
from __future__ import annotations

import json
import os
import shutil
import subprocess
import sys
from pathlib import Path

import pytest

from airlean import cli

REPO = Path(__file__).resolve().parents[2]
NATIVE = REPO / "examples" / "native"


def test_native_recipe_files_and_docs():
    doc = (REPO / "docs" / "custom-kernels.md").read_text(encoding="utf-8")
    for needle in ("swift test", "xcodebuild", "cargo test", "ctest", ".metallib"):
        assert needle in doc
    for rel in (
        "cmake_metal/CMakeLists.txt",
        "cmake_metal/kernel.metal",
        "cmake_metal/main.mm",
        "swift_metal/Package.swift",
        "swift_metal/Sources/MetalCheck/main.swift",
        "cargo_metal/Cargo.toml",
        "cargo_metal/src/lib.rs",
        "xcode_build_phase.sh",
    ):
        assert (NATIVE / rel).is_file(), rel


@pytest.mark.toolchain
def test_metallib_build_phase_script(tmp_path: Path):
    """Compile cmake_metal/kernel.metal -> default.metallib and check via xcode_build_phase.sh."""
    air = tmp_path / "kernel.air"
    lib = tmp_path / "default.metallib"
    subprocess.run(
        ["xcrun", "-sdk", "macosx", "metal", "-c", str(NATIVE / "cmake_metal" / "kernel.metal"), "-o", str(air)],
        check=True,
        timeout=120,
    )
    subprocess.run(["xcrun", "-sdk", "macosx", "metallib", str(air), "-o", str(lib)], check=True, timeout=120)

    spec = tmp_path / "launch.json"
    spec.write_text(
        json.dumps({
            "kernel": "vec_add",
            "grid": [64],
            "threadgroup": [32],
            "buffers": ["a=64:float32:arange", "b=64:float32:0"],
        }),
        encoding="utf-8",
    )
    airlean_bin = str(Path(sys.executable).parent / "airlean")
    env = {**os.environ, "AIRLEAN": airlean_bin, "METALLIB": str(lib), "AIRLEAN_SPEC": str(spec)}
    r = subprocess.run(["bash", str(NATIVE / "xcode_build_phase.sh")], env=env, capture_output=True, text=True, timeout=120)
    assert r.returncode == 0, r.stderr


@pytest.mark.gpu
def test_cmake_ctest_and_swift_recipes_live(tmp_path: Path):
    # 1) CMake + ctest + metallib build phase
    if shutil.which("cmake") and shutil.which("ctest"):
        bdir = tmp_path / "cmake_build"
        subprocess.run(["cmake", "-S", str(NATIVE / "cmake_metal"), "-B", str(bdir)], check=True, timeout=120)
        subprocess.run(["cmake", "--build", str(bdir)], check=True, timeout=120)
        rec = tmp_path / "ctest.jsonl"
        airlean_bin = str(Path(sys.executable).parent / "airlean")
        env_out = subprocess.run([airlean_bin, "env", "--out", str(rec)], capture_output=True, text=True, check=True, timeout=120).stdout
        run = subprocess.run(
            ["bash", "-euo", "pipefail", "-c", f"{env_out}\nctest --test-dir {bdir} --output-on-failure"],
            capture_output=True,
            text=True,
            timeout=120,
        )
        assert run.returncode == 0, run.stdout + run.stderr
        assert cli.main(["analyze", str(rec)]) == 0

    # 2) SwiftPM executable checked under AIRLean
    if shutil.which("swift"):
        sbuild = tmp_path / "swift_build"
        subprocess.run(
            ["swift", "build", "--package-path", str(NATIVE / "swift_metal"), "--scratch-path", str(sbuild)],
            check=True,
            timeout=120,
        )
        exe = sbuild / "debug" / "MetalCheck"
        assert exe.is_file()
        assert cli.main(["check", "--", str(exe)]) == 0
