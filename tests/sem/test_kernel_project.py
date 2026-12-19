"""`airlean kernel` multi-file project discovery (`compile_commands.json`, `.xcconfig`)
and `--list-kernels`."""
from __future__ import annotations

import json
from pathlib import Path

import pytest

from airlean import cli
from airlean.checks import kernel
from airlean.errors import FINDINGS, OK


@pytest.mark.toolchain
def test_discover_compile_commands_and_check_cmake_project(tmp_path: Path, capsys):
    """CMake-style multi-file project with headers + macros in `build/compile_commands.json`."""
    inc = tmp_path / "include"
    src_dir = tmp_path / "shaders"
    build = tmp_path / "build"
    inc.mkdir()
    src_dir.mkdir()
    build.mkdir()

    (inc / "common.h").write_text("#pragma once\n#define STRIDE SCALE_FACTOR\n")
    shader = src_dir / "vec.metal"
    shader.write_text(
        """#include <metal_stdlib>
#include "common.h"
using namespace metal;

kernel void scale_oob(device const float* inp [[buffer(0)]],
                      device float* out [[buffer(1)]],
                      uint tid [[thread_position_in_grid]]) {
    out[tid] = inp[tid + STRIDE];
}

kernel void scale_ok(device const float* inp [[buffer(0)]],
                     device float* out [[buffer(1)]],
                     uint tid [[thread_position_in_grid]]) {
    out[tid] = inp[tid] * (float)STRIDE;
}
"""
    )
    cc = build / "compile_commands.json"
    cc.write_text(json.dumps([{
        "directory": str(build),
        "file": str(shader),
        "arguments": [
            "xcrun", "metal", "-c",
            f"-I{inc}", "-DSCALE_FACTOR=4", "-std=metal3.2", "-fno-fast-math",
            str(shader), "-o", "vec.air",
        ],
    }]))

    # Auto-discovered from upward `build/compile_commands.json`!
    flags = kernel.discover_compile_commands(shader)
    assert str(inc.resolve()) in flags["include_dirs"]
    assert flags["defines"] == {"SCALE_FACTOR": "4"}
    assert flags["std"] == "metal3.2"
    assert flags["math_mode"] == "safe"

    # `--list-kernels --json -` lists both kernels and their buffers
    rc = cli.main(["kernel", str(shader), "--list-kernels", "--json", "-"])
    assert rc == OK
    listed = json.loads(capsys.readouterr().out)
    names = [k["name"] for k in listed["kernels"]]
    assert names == ["scale_ok", "scale_oob"]
    assert [b["name"] for b in listed["kernels"][0]["buffers"]] == ["inp", "out"]

    # Checking buggy kernel without passing -I or -D succeeds via compile_commands.json -> FINDINGS
    rc_bug = cli.main([
        "kernel", str(shader), "--kernel", "scale_oob",
        "--grid", "16", "--threadgroup", "16",
        "--buf", "inp=16:float32", "--buf", "out=16:float32",
        "--no-gpu",
    ])
    assert rc_bug == FINDINGS

    # Fixed kernel -> OK
    rc_ok = cli.main([
        "kernel", str(shader), "--kernel", "scale_ok",
        "--grid", "16", "--threadgroup", "16",
        "--buf", "inp=16:float32", "--buf", "out=16:float32",
        "--no-gpu",
    ])
    assert rc_ok == OK


@pytest.mark.toolchain
def test_parse_xcconfig_and_list_kernels_metallib(tmp_path: Path, capsys):
    """Xcode `.xcconfig` (with `#include`) extracts Metal flags and `--list-kernels` works on `.metallib`."""
    inc = tmp_path / "hdrs"
    inc.mkdir()
    (inc / "defs.h").write_text("#define BIAS 3u\n")
    (tmp_path / "Base.xcconfig").write_text(
        'MTL_HEADER_SEARCH_PATHS = $(SRCROOT)/hdrs\n'
        'MTL_LANGUAGE_REVISION = Metal32\n'
    )
    xc = tmp_path / "App.xcconfig"
    xc.write_text(
        '#include "Base.xcconfig"\n'
        'MTL_PREPROCESSOR_DEFINITIONS = $(inherited) EXTRA_ADD=2u\n'
        'MTL_FAST_MATH = NO\n'
    )
    parsed = kernel.parse_xcconfig(xc)
    assert str(inc.resolve()) in parsed["include_dirs"]
    assert parsed["defines"] == {"EXTRA_ADD": "2u"}
    assert parsed["std"] == "metal3.2"
    assert parsed["math_mode"] == "safe"

    shader = tmp_path / "app.metal"
    shader.write_text(
        """#include <metal_stdlib>
#include "defs.h"
using namespace metal;

kernel void add_bias(device const uint* a [[buffer(0)]],
                     device uint* out [[buffer(1)]],
                     uint tid [[thread_position_in_grid]]) {
    out[tid] = a[tid] + BIAS + EXTRA_ADD;
}
"""
    )
    rc = cli.main(["kernel", str(shader), "--xcconfig", str(xc), "--list-kernels"])
    assert rc == OK
    out = capsys.readouterr().out
    assert "add_bias" in out and "a[0]" in out and "out[1]" in out

    # Also verify `--list-kernels` on a compiled `.metallib`
    mlib = kernel.compile_to_metallib(shader, include_dirs=(inc,), defines={"EXTRA_ADD": "2u"})
    rc2 = cli.main(["kernel", str(mlib), "--list-kernels"])
    assert rc2 == OK
    assert "add_bias" in capsys.readouterr().out
