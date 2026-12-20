"""Tests for WebGPU Metal shader compiler target driver (`airlean.targets.webgpu`)."""
from __future__ import annotations

import os
import subprocess
from pathlib import Path

import pytest

from airlean.targets import webgpu


def test_webgpu_classifiers_and_list(capsys):
    assert webgpu.classify_webgpu_kernel("matmul_tiled") == "matmul"
    assert webgpu.classify_webgpu_kernel("workgroup_reduce_sum") == "reduce"
    assert webgpu.classify_webgpu_kernel("atomic_histogram") == "atomic"
    assert webgpu.classify_webgpu_kernel("main") == "elementwise"
    assert webgpu.classify_webgpu_kernel("unknown_xyz") == "other"

    assert webgpu.detect_shader_translator("struct tint_module_vars_struct { device float* a; };") == "tint"
    assert webgpu.detect_shader_translator("struct _buffer_sizes { uint size0; };") == "naga"
    assert webgpu.detect_shader_translator("kernel void k() {}") == "msl"

    assert webgpu.main(["--list"]) == 0
    out = capsys.readouterr().out
    assert "vector_add_ok" in out and "workgroup_reduce_race" in out


def test_wgsl_compiler_cli_wrapper_and_missing_tool(tmp_path: Path, monkeypatch):
    # Fake naga & tint scripts that emit valid MSL
    msl = (
        "#include <metal_stdlib>\nusing namespace metal;\n"
        "struct _buffer_sizes { uint s; };\n"
        "kernel void main_cs(device const float* a [[buffer(0)]], device float* out [[buffer(1)]], "
        "uint gid [[thread_position_in_grid]]) { out[gid] = a[gid]; }\n"
    )
    fake_naga = tmp_path / "naga"
    fake_naga.write_text(f"#!/bin/sh\ncat <<'EOF' > \"$2\"\n{msl}EOF\n", encoding="utf-8")
    os.chmod(fake_naga, 0o755)

    wgsl = tmp_path / "shader.wgsl"
    wgsl.write_text(webgpu.WGSL_WORKLOADS["vector_add_ok"].wgsl, encoding="utf-8")
    out_metal = tmp_path / "out.metal"
    tool, path = webgpu.compile_wgsl_to_msl(wgsl, out_metal, compiler="naga", compiler_bin=fake_naga)
    assert tool == "naga" and path == out_metal and "main_cs" in path.read_text(encoding="utf-8")

    # Missing compiler returns clean FileNotFoundError
    monkeypatch.setattr(webgpu.shutil, "which", lambda _name: None)
    with pytest.raises(FileNotFoundError, match="no WGSL->MSL compiler found"):
        webgpu.compile_wgsl_to_msl(wgsl, tmp_path / "missing.metal", compiler="auto")


@pytest.mark.toolchain
def test_webgpu_naga_and_tint_msl_buggy_fixed_pairs(tmp_path: Path):
    """Verify Naga-style OOB and Tint-style workgroup-barrier race buggy/fixed pairs through run_pipeline."""
    naga_ok = (
        "#include <metal_stdlib>\nusing namespace metal;\n"
        "struct _buffer_sizes { uint size0; };\n"
        "kernel void vector_add(device const float* a [[buffer(0)]], device float* out [[buffer(1)]], "
        "uint gid [[thread_position_in_grid]]) {\n"
        "    if (gid < 32u) { out[gid] = a[gid] * 2.0f; }\n"
        "}\n"
    )
    naga_oob = (
        "#include <metal_stdlib>\nusing namespace metal;\n"
        "struct _buffer_sizes { uint size0; };\n"
        "kernel void vector_add_oob(device const float* a [[buffer(0)]], device float* out [[buffer(1)]], "
        "uint gid [[thread_position_in_grid]]) {\n"
        "    out[gid + 1u] = a[gid] * 2.0f;\n"
        "}\n"
    )
    rec_ok = webgpu.build_synthetic_dispatch_for_msl(naga_ok, tmp_path / "naga_ok.jsonl")
    rec_oob = webgpu.build_synthetic_dispatch_for_msl(naga_oob, tmp_path / "naga_oob.jsonl")
    r_ok = webgpu.analyze_recording(rec_ok, gpu=False, workers=1)
    r_oob = webgpu.analyze_recording(rec_oob, gpu=False, workers=1)
    assert r_ok["translators"] == {"naga": 1} and r_ok["exit_code"] == 0, r_ok
    assert r_oob["translators"] == {"naga": 1} and r_oob["exit_code"] == 1, r_oob
    assert any(f["kind"] == "oob-write" and f["tier"] == "definite" for f in r_oob["findings"]), r_oob["findings"]

    tint_ok = (
        "#include <metal_stdlib>\nusing namespace metal;\n"
        "struct tint_module_vars_struct { device const float* src; device float* dst; };\n"
        "kernel void wg_rev_ok(device const float* src [[buffer(0)]], device float* dst [[buffer(1)]], "
        "uint lid [[thread_position_in_threadgroup]]) {\n"
        "    threadgroup float scratch[64];\n"
        "    scratch[lid] = src[lid];\n"
        "    threadgroup_barrier(mem_flags::mem_threadgroup);\n"
        "    dst[lid] = scratch[63u - lid];\n"
        "}\n"
    )
    tint_race = (
        "#include <metal_stdlib>\nusing namespace metal;\n"
        "struct tint_module_vars_struct { device const float* src; device float* dst; };\n"
        "kernel void wg_rev_race(device const float* src [[buffer(0)]], device float* dst [[buffer(1)]], "
        "uint lid [[thread_position_in_threadgroup]]) {\n"
        "    threadgroup float scratch[64];\n"
        "    scratch[lid] = src[lid];\n"
        "    dst[lid] = scratch[63u - lid];\n"
        "}\n"
    )
    rec_tok = webgpu.build_synthetic_dispatch_for_msl(
        tint_ok, tmp_path / "tint_ok.jsonl", grid=(64, 1, 1), tg=(64, 1, 1), buffer_lengths=(256, 256)
    )
    rec_trace = webgpu.build_synthetic_dispatch_for_msl(
        tint_race, tmp_path / "tint_race.jsonl", grid=(64, 1, 1), tg=(64, 1, 1), buffer_lengths=(256, 256)
    )
    rt_ok = webgpu.analyze_recording(rec_tok, gpu=False, workers=1)
    rt_race = webgpu.analyze_recording(rec_trace, gpu=False, workers=1)
    assert rt_ok["translators"] == {"tint": 1} and rt_ok["exit_code"] == 0, rt_ok
    assert rt_race["translators"] == {"tint": 1} and rt_race["exit_code"] == 1, rt_race
    assert any("race" in f["kind"] and f["tier"] == "definite" for f in rt_race["findings"]), rt_race["findings"]


@pytest.mark.gpu
def test_webgpu_live_native_metal_compute_harness(tmp_path: Path):
    """Compile a native macOS Metal harness executing Tint-style MSL and verify live record + analyze."""
    harness_m = tmp_path / "dawn_compute_test.m"
    harness_m.write_text(r'''
#import <Foundation/Foundation.h>
#import <Metal/Metal.h>
#include <stdio.h>

static NSString *kSrc = @
"#include <metal_stdlib>\n"
"using namespace metal;\n"
"struct tint_module_vars_struct { device const float* a; device float* out; };\n"
"kernel void tint_vector_add(\n"
"    device const float* a [[buffer(0)]],\n"
"    device float* out [[buffer(1)]],\n"
"    uint gid [[thread_position_in_grid]]) {\n"
"    out[gid] = a[gid] + 1.0f;\n"
"}\n";

int main(void) {
    @autoreleasepool {
        id<MTLDevice> dev = MTLCreateSystemDefaultDevice();
        NSError *err = nil;
        id<MTLLibrary> lib = [dev newLibraryWithSource:kSrc options:nil error:&err];
        if (!lib) { fprintf(stderr, "compile err: %s\n", [[err description] UTF8String]); return 1; }
        id<MTLFunction> fn = [lib newFunctionWithName:@"tint_vector_add"];
        id<MTLComputePipelineState> pso = [dev newComputePipelineStateWithFunction:fn error:&err];
        id<MTLBuffer> a = [dev newBufferWithLength:32 * 4 options:MTLResourceStorageModeShared];
        id<MTLBuffer> out = [dev newBufferWithLength:32 * 4 options:MTLResourceStorageModeShared];
        float *ap = (float *)a.contents;
        for (int i = 0; i < 32; i++) ap[i] = (float)i;
        id<MTLCommandQueue> q = [dev newCommandQueue];
        id<MTLCommandBuffer> cb = [q commandBuffer];
        id<MTLComputeCommandEncoder> enc = [cb computeCommandEncoder];
        [enc setComputePipelineState:pso];
        [enc setBuffer:a offset:0 atIndex:0];
        [enc setBuffer:out offset:0 atIndex:1];
        [enc dispatchThreads:MTLSizeMake(32, 1, 1) threadsPerThreadgroup:MTLSizeMake(32, 1, 1)];
        [enc endEncoding];
        [cb commit];
        [cb waitUntilCompleted];
        return cb.status == MTLCommandBufferStatusCompleted ? 0 : 1;
    }
}
''', encoding="utf-8")
    bin_path = tmp_path / "dawn_compute_test"
    subprocess.run(
        ["clang", "-fobjc-arc", "-framework", "Foundation", "-framework", "Metal",
         str(harness_m), "-o", str(bin_path)],
        check=True,
        timeout=120,
    )
    rec = tmp_path / "dawn.jsonl"
    ds = webgpu.record_binary(bin_path, rec)
    assert len(ds) == 1
    summary = webgpu.analyze_recording(rec, gpu=True, workers=1)
    assert summary["dispatches"] == 1
    assert summary["translators"] == {"tint": 1}
    assert summary["exit_code"] == 0, summary["findings"]
