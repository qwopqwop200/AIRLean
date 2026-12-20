"""Tests for OpenMM Metal (`airlean.targets.openmm`) target driver."""
from __future__ import annotations

import os
import subprocess

import pytest

from airlean.targets import openmm


def test_classify_openmm_kernel_and_workloads():
    assert openmm.classify_openmm_kernel("computeNonbonded_tile32") == "nonbonded"
    assert openmm.classify_openmm_kernel("computeHarmonicBonds") == "bonded"
    assert openmm.classify_openmm_kernel("integrateVerletPart1") == "integration"
    assert openmm.classify_openmm_kernel("reduceEnergyBuffer") == "reduction"
    assert openmm.classify_openmm_kernel("custom_foo") == "other"
    assert {"lennard_jones", "harmonic_bonded", "nonbonded_cutoff"} <= set(openmm.WORKLOADS)


def test_discover_test_binaries(tmp_path):
    (tmp_path / "TestMetalNonbondedForce").write_text("#!/bin/sh\nexit 0\n")
    os.chmod(tmp_path / "TestMetalNonbondedForce", 0o755)
    (tmp_path / "TestMetalHarmonicBondForce").write_text("#!/bin/sh\nexit 0\n")
    os.chmod(tmp_path / "TestMetalHarmonicBondForce", 0o755)
    (tmp_path / "TestMetalNonbondedForce.o").write_bytes(b"obj")
    os.chmod(tmp_path / "TestMetalNonbondedForce.o", 0o755)

    all_bins = openmm.discover_test_binaries(tmp_path)
    assert [p.name for p in all_bins] == ["TestMetalHarmonicBondForce", "TestMetalNonbondedForce"]
    nb = openmm.discover_test_binaries(tmp_path, pattern="nonbonded")
    assert [p.name for p in nb] == ["TestMetalNonbondedForce"]


@pytest.mark.gpu
def test_openmm_target_live_atomics_force_harness(tmp_path):
    """Compile and run an OpenMM-style fixed-point atomic force-accumulation Metal harness
    through `openmm.record_binary` and `openmm.analyze_recording` on Apple Silicon."""
    harness_m = tmp_path / "TestMetalNonbondedForce.m"
    harness_m.write_text(r'''
#import <Foundation/Foundation.h>
#import <Metal/Metal.h>
#include <stdio.h>
#include <stdint.h>

static NSString *kSrc = @
"#include <metal_stdlib>\n"
"using namespace metal;\n"
"kernel void computeNonbondedFixedPoint(\n"
"    device const float4* posq [[buffer(0)]],\n"
"    device atomic_int* forceFixed [[buffer(1)]],\n"
"    uint gid [[thread_position_in_grid]]) {\n"
"    float4 p = posq[gid];\n"
"    int fx = int(p.x * 1024.0f);\n"
"    atomic_fetch_add_explicit(&forceFixed[gid], fx, memory_order_relaxed);\n"
"}\n";

int main(void) {
    @autoreleasepool {
        id<MTLDevice> dev = MTLCreateSystemDefaultDevice();
        NSError *err = nil;
        id<MTLLibrary> lib = [dev newLibraryWithSource:kSrc options:nil error:&err];
        if (!lib) { fprintf(stderr, "compile err: %s\n", [[err description] UTF8String]); return 1; }
        id<MTLFunction> fn = [lib newFunctionWithName:@"computeNonbondedFixedPoint"];
        id<MTLComputePipelineState> pso = [dev newComputePipelineStateWithFunction:fn error:&err];
        id<MTLBuffer> posq = [dev newBufferWithLength:64 * 16 options:MTLResourceStorageModeShared];
        id<MTLBuffer> force = [dev newBufferWithLength:64 * 4 options:MTLResourceStorageModeShared];
        float *p = (float *)posq.contents;
        for (int i = 0; i < 64; i++) { p[4*i] = 0.25f * (float)(i + 1); p[4*i+1] = 0; p[4*i+2] = 0; p[4*i+3] = 1; }
        memset(force.contents, 0, 64 * 4);
        id<MTLCommandQueue> q = [dev newCommandQueue];
        id<MTLCommandBuffer> cb = [q commandBuffer];
        id<MTLComputeCommandEncoder> enc = [cb computeCommandEncoder];
        [enc setComputePipelineState:pso];
        [enc setBuffer:posq offset:0 atIndex:0];
        [enc setBuffer:force offset:0 atIndex:1];
        [enc dispatchThreads:MTLSizeMake(64, 1, 1) threadsPerThreadgroup:MTLSizeMake(32, 1, 1)];
        [enc endEncoding];
        [cb commit];
        [cb waitUntilCompleted];
        return cb.status == MTLCommandBufferStatusCompleted ? 0 : 1;
    }
}
''', encoding="utf-8")
    bin_path = tmp_path / "TestMetalNonbondedForce"
    subprocess.run(
        ["clang", "-fobjc-arc", "-framework", "Foundation", "-framework", "Metal",
         str(harness_m), "-o", str(bin_path)],
        check=True,
        timeout=120,
    )
    root = tmp_path / "out"
    rec = openmm.record_binary(bin_path, root)
    assert rec["program_ok"] and rec["dispatches"] == 1
    assert rec["atomics_dispatches"] == 1
    assert rec["categories"] == {"nonbonded": 1}

    res = openmm.analyze_recording(root, name=rec["run"], workers=1, atomics_only=True)
    assert res["selected"] == 1
    assert res["bugs"] == 0, res["findings"]


@pytest.mark.toolchain
def test_openmm_synthetic_buggy_and_fixed_atomics_gpu_free(tmp_path, monkeypatch):
    """L5: GPU-free synthetic OpenMM atomic force-accumulation buggy/fixed pair through openmm.analyze_recording."""
    import struct

    from airlean.dispatch import BufferBinding, Dispatch

    monkeypatch.setenv("AIRLEAN_NO_GPU", "1")
    ok_src = (
        "#include <metal_stdlib>\nusing namespace metal;\n"
        "kernel void computeNonbondedFixedPoint(device const float4* posq [[buffer(0)]], "
        "device atomic_int* forceFixed [[buffer(1)]], uint gid [[thread_position_in_grid]]) {\n"
        "    int fx = int(posq[gid].x * 1024.0f);\n"
        "    atomic_fetch_add_explicit(&forceFixed[gid], fx, memory_order_relaxed);\n"
        "}\n"
    )
    bug_src = (
        "#include <metal_stdlib>\nusing namespace metal;\n"
        "kernel void computeNonbondedFixedPointOob(device const float4* posq [[buffer(0)]], "
        "device atomic_int* forceFixed [[buffer(1)]], uint gid [[thread_position_in_grid]]) {\n"
        "    int fx = int(posq[gid].x * 1024.0f);\n"
        "    atomic_fetch_add_explicit(&forceFixed[gid + 1], fx, memory_order_relaxed);\n"
        "}\n"
    )
    posq_bytes = b"".join(struct.pack("<4f", 0.25 * (i + 1), 0.0, 0.0, 1.0) for i in range(16))
    bufs = [
        BufferBinding(0, len(posq_bytes), buffer_id="0xa", alloc_length=len(posq_bytes), data=posq_bytes, data_valid=True),
        BufferBinding(1, 16 * 4, buffer_id="0xb", alloc_length=16 * 4, data=bytes(16 * 4), data_valid=True),
    ]
    root = tmp_path / "openmm_out"
    (root / "rec").mkdir(parents=True)
    (root / "rec" / "ok.jsonl").write_text(Dispatch(
        kernel="computeNonbondedFixedPoint", seq=0, pid=1, library_kind="source", source=ok_src,
        dispatch_kind="threads", grid=(16, 1, 1), threads_per_threadgroup=(16, 1, 1), buffers=bufs,
    ).to_json() + "\n")
    (root / "rec" / "bug.jsonl").write_text(Dispatch(
        kernel="computeNonbondedFixedPointOob", seq=0, pid=1, library_kind="source", source=bug_src,
        dispatch_kind="threads", grid=(16, 1, 1), threads_per_threadgroup=(16, 1, 1), buffers=bufs,
    ).to_json() + "\n")

    r_ok = openmm.analyze_recording(root, name="ok", workers=1, atomics_only=True)
    assert r_ok["selected"] == 1 and r_ok["bugs"] == 0, r_ok

    r_bug = openmm.analyze_recording(root, name="bug", workers=1, atomics_only=True)
    assert r_bug["selected"] == 1 and r_bug["bugs"] >= 1, r_bug
    assert any(f["kind"] == "oob-write" and f["tier"] == "definite" for f in r_bug["findings"]), r_bug["findings"]
