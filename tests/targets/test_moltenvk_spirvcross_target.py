"""Tests for MoltenVK / SPIRV-Cross compute target driver (`airlean.targets.moltenvk`)."""
from __future__ import annotations

import os
import subprocess
from pathlib import Path

import pytest

from airlean.targets import moltenvk


def test_moltenvk_classifiers_env_list_and_missing_tools(tmp_path: Path, monkeypatch, capsys):
    assert moltenvk.classify_moltenvk_kernel("coopmat_gemm") == "matmul"
    assert moltenvk.classify_moltenvk_kernel("subgroup_reduce") == "subgroup"
    assert moltenvk.classify_moltenvk_kernel("shared_barrier_rev") == "shared_barrier"
    assert moltenvk.classify_moltenvk_kernel("main0") == "ssbo"
    assert moltenvk.classify_moltenvk_kernel("unknown_xyz") == "other"

    assert moltenvk.detect_spirvcross_msl("kernel void main0(device float* b [[buffer(0)]]) {}")
    assert moltenvk.detect_spirvcross_msl("// SPIRV-Cross generated\nkernel void k() {}")
    assert not moltenvk.detect_spirvcross_msl("kernel void k() {}")

    env = moltenvk.moltenvk_env(argument_buffers=True, debug=True, icd="/opt/mvk.json")
    assert env == {
        "MVK_CONFIG_USE_METAL_ARGUMENT_BUFFERS": "1",
        "MVK_CONFIG_DEBUG": "1",
        "VK_ICD_FILENAMES": "/opt/mvk.json",
    }

    assert moltenvk.main(["--list"]) == 0
    out = capsys.readouterr().out
    assert "ssbo_oob_write" in out and "shared_barrier_race" in out

    monkeypatch.setattr(moltenvk.shutil, "which", lambda _name: None)
    with pytest.raises(FileNotFoundError, match="no GLSL->SPIR-V compiler found"):
        moltenvk.compile_glsl_to_spv(tmp_path / "a.comp", tmp_path / "a.spv")
    with pytest.raises(FileNotFoundError, match="spirv-cross not found"):
        moltenvk.translate_spv_to_msl(tmp_path / "a.spv", tmp_path / "a.metal")


@pytest.mark.toolchain
def test_moltenvk_spirvcross_pipeline_and_buggy_fixed_pairs(tmp_path: Path, monkeypatch):
    """Test fake glslangValidator + spirv-cross CLI plumbing and real SPIRV-Cross MSL OOB/race/align pairs."""
    monkeypatch.setattr(moltenvk, "OUT", tmp_path)

    spv_oob_msl = (
        "#include <metal_stdlib>\nusing namespace metal;\n"
        "// SPIRV-Cross generated\n"
        "struct InBuf { float data[32]; };\n"
        "struct OutBuf { float data[32]; };\n"
        "kernel void main0(const device InBuf& inp [[buffer(0)]], device OutBuf& outp [[buffer(1)]], "
        "uint3 gl_GlobalInvocationID [[thread_position_in_grid]]) {\n"
        "    outp.data[gl_GlobalInvocationID.x + 1u] = inp.data[gl_GlobalInvocationID.x] * 2.0f;\n"
        "}\n"
    )
    spv_ok_msl = (
        "#include <metal_stdlib>\nusing namespace metal;\n"
        "// SPIRV-Cross generated\n"
        "struct InBuf { float data[32]; };\n"
        "struct OutBuf { float data[32]; };\n"
        "kernel void main0(const device InBuf& inp [[buffer(0)]], device OutBuf& outp [[buffer(1)]], "
        "uint3 gl_GlobalInvocationID [[thread_position_in_grid]]) {\n"
        "    if (gl_GlobalInvocationID.x < 32u) {\n"
        "        outp.data[gl_GlobalInvocationID.x] = inp.data[gl_GlobalInvocationID.x] * 2.0f;\n"
        "    }\n"
        "}\n"
    )

    fake_glslang = tmp_path / "glslangValidator"
    fake_glslang.write_text(
        "#!/bin/sh\nout=\"\"\nwhile [ $# -gt 0 ]; do\n"
        "  if [ \"$1\" = \"-o\" ]; then out=\"$2\"; shift 2; else shift 1; fi\n"
        "done\nprintf 'SPV' > \"$out\"\n",
        encoding="utf-8",
    )
    os.chmod(fake_glslang, 0o755)

    def make_fake_spvc(path: Path, msl_text: str) -> Path:
        path.write_text(
            "#!/bin/sh\nout=\"\"\nwhile [ $# -gt 0 ]; do\n"
            "  if [ \"$1\" = \"--output\" ]; then out=\"$2\"; shift 2; else shift 1; fi\n"
            "done\n"
            f"cat <<'EOF' > \"$out\"\n{msl_text}EOF\n",
            encoding="utf-8",
        )
        os.chmod(path, 0o755)
        return path

    rc_ok = moltenvk.main([
        "--builtin", "ssbo_align_ok",
        "--glslang", str(fake_glslang),
        "--spirv-cross", str(make_fake_spvc(tmp_path / "spvc_ok", spv_ok_msl)),
        "--tag", "mvk_ok", "--no-gpu",
    ])
    assert rc_ok == 0

    rc_oob = moltenvk.main([
        "--builtin", "ssbo_oob_write",
        "--glslang", str(fake_glslang),
        "--spirv-cross", str(make_fake_spvc(tmp_path / "spvc_oob", spv_oob_msl)),
        "--tag", "mvk_oob", "--no-gpu",
    ])
    assert rc_oob == 1

    # Shared-memory barrier buggy/fixed pair (64 threads = 2 SIMD groups)
    sh_ok = (
        "#include <metal_stdlib>\nusing namespace metal;\n"
        "kernel void main0(device const float* inp [[buffer(0)]], device float* outp [[buffer(1)]], "
        "uint lid [[thread_position_in_threadgroup]]) {\n"
        "    threadgroup float scratch[64];\n"
        "    scratch[lid] = inp[lid];\n"
        "    threadgroup_barrier(mem_flags::mem_threadgroup);\n"
        "    outp[lid] = scratch[63u - lid];\n"
        "}\n"
    )
    sh_race = (
        "#include <metal_stdlib>\nusing namespace metal;\n"
        "kernel void main0(device const float* inp [[buffer(0)]], device float* outp [[buffer(1)]], "
        "uint lid [[thread_position_in_threadgroup]]) {\n"
        "    threadgroup float scratch[64];\n"
        "    scratch[lid] = inp[lid];\n"
        "    outp[lid] = scratch[63u - lid];\n"
        "}\n"
    )
    rec_sh_ok = moltenvk.build_synthetic_dispatch_for_msl(
        sh_ok, tmp_path / "sh_ok.jsonl", grid=(64, 1, 1), tg=(64, 1, 1), buffer_lengths=(256, 256)
    )
    rec_sh_race = moltenvk.build_synthetic_dispatch_for_msl(
        sh_race, tmp_path / "sh_race.jsonl", grid=(64, 1, 1), tg=(64, 1, 1), buffer_lengths=(256, 256)
    )
    r_ok = moltenvk.analyze_recording(rec_sh_ok, gpu=False, workers=1)
    r_race = moltenvk.analyze_recording(rec_sh_race, gpu=False, workers=1)
    assert r_ok["spirvcross_marked"] == 1 and r_ok["exit_code"] == 0, r_ok
    assert r_race["spirvcross_marked"] == 1 and r_race["exit_code"] == 1, r_race
    assert any("race" in f["kind"] and f["tier"] == "definite" for f in r_race["findings"]), r_race["findings"]


@pytest.mark.gpu
def test_moltenvk_live_metal_compute_harness(tmp_path: Path):
    """Compile a native macOS Metal binary dispatching SPIRV-Cross-style `main0` MSL and verify live record + analyze."""
    harness_m = tmp_path / "vk_compute_test.m"
    harness_m.write_text(r'''
#import <Foundation/Foundation.h>
#import <Metal/Metal.h>
#include <stdio.h>

static NSString *kSrc = @
"#include <metal_stdlib>\n"
"using namespace metal;\n"
"// SPIRV-Cross generated\n"
"kernel void main0(\n"
"    device const float* inp [[buffer(0)]],\n"
"    device float* outp [[buffer(1)]],\n"
"    uint gid [[thread_position_in_grid]]) {\n"
"    outp[gid] = inp[gid] * 2.0f;\n"
"}\n";

int main(void) {
    @autoreleasepool {
        id<MTLDevice> dev = MTLCreateSystemDefaultDevice();
        NSError *err = nil;
        id<MTLLibrary> lib = [dev newLibraryWithSource:kSrc options:nil error:&err];
        if (!lib) { fprintf(stderr, "compile err: %s\n", [[err description] UTF8String]); return 1; }
        id<MTLFunction> fn = [lib newFunctionWithName:@"main0"];
        id<MTLComputePipelineState> pso = [dev newComputePipelineStateWithFunction:fn error:&err];
        id<MTLBuffer> inp = [dev newBufferWithLength:32 * 4 options:MTLResourceStorageModeShared];
        id<MTLBuffer> outp = [dev newBufferWithLength:32 * 4 options:MTLResourceStorageModeShared];
        float *p = (float *)inp.contents;
        for (int i = 0; i < 32; i++) p[i] = (float)i;
        id<MTLCommandQueue> q = [dev newCommandQueue];
        id<MTLCommandBuffer> cb = [q commandBuffer];
        id<MTLComputeCommandEncoder> enc = [cb computeCommandEncoder];
        [enc setComputePipelineState:pso];
        [enc setBuffer:inp offset:0 atIndex:0];
        [enc setBuffer:outp offset:0 atIndex:1];
        [enc dispatchThreads:MTLSizeMake(32, 1, 1) threadsPerThreadgroup:MTLSizeMake(32, 1, 1)];
        [enc endEncoding];
        [cb commit];
        [cb waitUntilCompleted];
        return cb.status == MTLCommandBufferStatusCompleted ? 0 : 1;
    }
}
''', encoding="utf-8")
    bin_path = tmp_path / "vk_compute_test"
    subprocess.run(
        ["clang", "-fobjc-arc", "-framework", "Foundation", "-framework", "Metal",
         str(harness_m), "-o", str(bin_path)],
        check=True,
        timeout=120,
    )
    rec = tmp_path / "mvk.jsonl"
    ds = moltenvk.record_binary(bin_path, rec, argument_buffers=True)
    assert len(ds) == 1
    summary = moltenvk.analyze_recording(rec, gpu=True, workers=1)
    assert summary["dispatches"] == 1 and summary["spirvcross_marked"] == 1
    assert summary["exit_code"] == 0, summary["findings"]
