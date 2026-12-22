"""Unit and live GPU tests for GPU-written Indirect Command Buffer (ICB) recording & Stage A replay."""
from __future__ import annotations

import hashlib
import json
import struct
import subprocess
from pathlib import Path

import pytest

from airlean.dispatch import CONFIRMED, SUSPECT, BufferBinding, BytesBinding, Dispatch
from airlean.gpu.check import (
    IcbChainState,
    IcbProducerStep,
    _cb_waves,
    assess_icb_chain,
    check_dispatches,
    icb_validation_findings,
)
from airlean.gpu.runner import GpuResult
from airlean.hazard import load_traces
from airlean.record.reader import (
    ICB_COMPUTE_COMMAND_TYPES,
    IcbDescriptor,
    parse_icb_exec,
    read_dispatches,
    validate_icb_descriptor,
)
from airlean.record.recorder import record
from airlean.record.validate import validate

# --------------------------------------------------------------------------- helpers

_PRODUCER_SRC = """
#include <metal_stdlib>
using namespace metal;
struct ICBArgs {
    command_buffer icb;
    compute_pipeline_state pso;
    device float* dst;
};
kernel void encode_icb(constant ICBArgs& args [[buffer(0)]], uint tid [[thread_position_in_grid]]) {
    if (tid == 0) {
        compute_command cmd(args.icb, 0);
        cmd.set_compute_pipeline_state(args.pso);
        cmd.set_kernel_buffer(args.dst, 0);
        cmd.concurrent_dispatch_threads(uint3(4, 1, 1), uint3(4, 1, 1));
    }
}
"""

_TARGET_SRC = """
#include <metal_stdlib>
using namespace metal;
kernel void target_buggy(device float* dst [[buffer(0)]], uint tid [[thread_position_in_grid]]) {
    dst[tid + 100] = 42.0f;
}
"""


def _valid_desc(**overrides) -> dict:
    d = {
        "command_types": 64,  # MTLIndirectCommandTypeConcurrentDispatchThreads
        "inherit_buffers": False,
        "inherit_pipeline_state": False,
        "max_kernel_buffer_bind_count": 4,
        "max_kernel_tgmem_bind_count": 0,
        "support_ray_tracing": False,
        "max_count": 4,
        "options": 0,
    }
    d.update(overrides)
    return d


def _make_producer(
    *,
    seq: int = 0,
    cb: int = 1,
    icb_id: str = "0xicb1",
    pso_id: str = "0xpso1",
    dst_id: str = "0xdst1",
    target_spec: dict | None = None,
    inputs_exact: bool = True,
    plain_ok: bool = True,
    sure: bool = True,
    uses_atomics: bool = False,
) -> IcbProducerStep:
    if target_spec is None:
        target_spec = {
            "kernel": "target_buggy",
            "library_kind": "source",
            "source": _TARGET_SRC,
            "compile_options": {},
            "function_constants": {},
            "pipeline_options": {"supportIndirectCommandBuffers": True},
        }
    d = Dispatch(
        kernel="encode_icb",
        library_kind="source",
        source=_PRODUCER_SRC,
        dispatch_kind="threads",
        grid=(1, 1, 1),
        threads_per_threadgroup=(1, 1, 1),
        bytes_args=[BytesBinding(index=0, data=b"\x00" * 24)],
        resources=[
            BufferBinding(
                index=-1,
                length=16,
                offset=0,
                buffer_id=dst_id,
                alloc_length=16,
                data=b"\x00" * 16,
                data_valid=inputs_exact,
            )
        ],
        pointer_fixups=[{"in": "bytes", "index": 0, "offset": 16, "target": dst_id, "target_offset": 0}],
        origin="rec:pid=1",
        seq=seq,
        command_buffer=cb,
        pid=1,
        epoch=1,
        extra={
            "icb_fixups": [{"in": "bytes", "index": 0, "offset": 0, "icb": icb_id, "descriptor": _valid_desc()}],
            "pso_fixups": [{"in": "bytes", "index": 0, "offset": 8, "pso": pso_id}],
            "icb_pipelines": {pso_id: target_spec},
            "icb_resources": [{"icb": icb_id, "usage": 3, "descriptor": _valid_desc()}],
        },
    )
    return IcbProducerStep(
        dispatch=d,
        rd=d,
        code=None,
        inputs={},
        inputs_exact=inputs_exact,
        plain_ok=plain_ok,
        sure=sure,
        uses_atomics=uses_atomics,
        seq=seq,
        command_buffer=cb,
        key=d.key(),
    )


def _make_icb_exec(
    *,
    seq: int = 1,
    cb: int = 1,
    icb_id: str = "0xicb1",
    dst_id: str = "0xdst1",
    dst_valid: bool = True,
    range_val: list[int] | None = None,
    indirect_range: dict | None = None,
    meta_overrides: dict | None = None,
    origin: str = "rec:pid=1 icb_exec(range)",
    extra_resources: list[BufferBinding] | None = None,
) -> Dispatch:
    if range_val is None and indirect_range is None:
        range_val = [0, 1]
    meta = {
        "icb": icb_id,
        "uid": 10,
        "descriptor": _valid_desc(),
        "range": range_val,
        "indirect_range": indirect_range,
        "how": "range",
        "resource_usages": {dst_id: 3},
        "heaps_used": False,
        "has_cpu_commands": False,
        "post_write_blit": False,
        "has_icb_copy": False,
        "producer_seqs": [[cb, 0]],
    }
    if meta_overrides:
        meta.update(meta_overrides)
    resources = [
        BufferBinding(
            index=-1,
            length=16,
            offset=0,
            buffer_id=dst_id,
            alloc_length=16,
            data=b"\x00" * 16 if dst_valid else None,
            data_valid=dst_valid,
        )
    ]
    if extra_resources:
        resources.extend(extra_resources)
    return Dispatch(
        kernel="<icb_exec>",
        library_kind="unknown",
        dispatch_kind="icb_exec",
        grid=(1, 1, 1),
        threads_per_threadgroup=(1, 1, 1),
        resources=resources,
        origin=origin,
        seq=seq,
        command_buffer=cb,
        pid=1,
        epoch=1,
        extra={"icb_exec": meta},
    )


# --------------------------------------------------------------------------- non-GPU unit tests


def test_validate_icb_descriptor_valid_and_invalid():
    desc, why = validate_icb_descriptor(_valid_desc(command_types=ICB_COMPUTE_COMMAND_TYPES, max_kernel_tgmem_bind_count=2))
    assert why == ""
    assert desc == IcbDescriptor(
        command_types=ICB_COMPUTE_COMMAND_TYPES,
        inherit_buffers=False,
        inherit_pipeline_state=False,
        max_kernel_buffer_bind_count=4,
        max_kernel_tgmem_bind_count=2,
        support_ray_tracing=False,
        max_count=4,
        options=0,
    )

    # Invalid cases
    bad_cases = [
        None,
        "not-a-dict",
        _valid_desc(command_types=0),
        _valid_desc(command_types=1),  # MTLIndirectCommandTypeDraw (render, not compute)
        _valid_desc(command_types=64 | 1),  # mixed compute + render
        _valid_desc(inherit_buffers="no"),
        _valid_desc(inherit_pipeline_state=1),
        _valid_desc(max_kernel_buffer_bind_count=32),
        _valid_desc(max_kernel_tgmem_bind_count=-1),
        _valid_desc(support_ray_tracing="yes"),
        _valid_desc(max_count=0),
        _valid_desc(options=-1),
    ]
    for bad in bad_cases:
        res, err = validate_icb_descriptor(bad)
        assert res is None and err, f"expected failure for {bad!r}"


def test_parse_icb_exec_direct_and_indirect_ranges():
    d_direct = _make_icb_exec(range_val=[1, 2])
    spec, why = parse_icb_exec(d_direct)
    assert why == "" and spec is not None
    assert spec.icb_id == "0xicb1"
    assert spec.range == (1, 2)
    assert spec.indirect_range is None
    assert spec.resource_usages == {"0xdst1": 3}

    d_ind = _make_icb_exec(range_val=None, indirect_range={"buffer": "0xib", "offset": 8})
    spec_i, why_i = parse_icb_exec(d_ind)
    assert why_i == "" and spec_i is not None
    assert spec_i.range is None
    assert spec_i.indirect_range == ("0xib", 8)

    # Invalid parse cases
    non_icb = Dispatch(kernel="k", dispatch_kind="threads")
    assert parse_icb_exec(non_icb)[0] is None

    # Range out of bounds of max_count (4)
    d_oob = _make_icb_exec(range_val=[2, 3])
    assert parse_icb_exec(d_oob)[0] is None

    # Both range and indirect_range specified
    d_both = _make_icb_exec(range_val=[0, 1], meta_overrides={"indirect_range": {"buffer": "0xib", "offset": 0}})
    assert parse_icb_exec(d_both)[0] is None

    # Neither range nor indirect_range
    d_neither = _make_icb_exec(range_val=[0, 1], meta_overrides={"range": None, "indirect_range": None})
    assert parse_icb_exec(d_neither)[0] is None

    # Bad resource_usages
    d_badu = _make_icb_exec(meta_overrides={"resource_usages": {"0xdst1": -5}})
    assert parse_icb_exec(d_badu)[0] is None


def test_reader_resolves_icb_pipelines_source_blob_and_validate_accepts_icb_exec(tmp_path: Path):
    """reader._dispatch resolves `source_blob` inside `icb_pipelines`, and validate() accepts
    `dispatch_kind == 'icb_exec'` with zero problems and zero gaps."""
    rec = tmp_path / "icb_rec.jsonl"
    src_bytes = _TARGET_SRC.encode("utf-8")
    blob_id = hashlib.sha256(b"\x00" + src_bytes).digest()[:16]
    hdr = struct.pack("<16sIIBB2x", blob_id, len(src_bytes), len(src_bytes), 0, 0)
    Path(f"{rec}.blobs").write_bytes(hdr + src_bytes)

    meta_lines = [
        {
            "phase": "start",
            "pid": 1,
            "epoch": 1,
            "format": "airlean-recording",
            "format_version": "2.5",
            "requires": ["snapshot-validity", "blob-store", "icb-range", "mtl4-order", "aligned-chunks"],
            "dispatches": 0,
        },
        {"phase": "exit", "pid": 1, "epoch": 1, "dispatches": 2, "unsupported": []},
    ]
    Path(f"{rec}.meta.jsonl").write_text("".join(json.dumps(m) + "\n" for m in meta_lines))

    prod_line = {
        "kernel": "encode_icb",
        "library_kind": "source",
        "source": _PRODUCER_SRC,
        "compile_options": {},
        "function_constants": {},
        "dispatch_kind": "threads",
        "grid": [1, 1, 1],
        "threads_per_threadgroup": [1, 1, 1],
        "threadgroup_memory": {},
        "buffers": [],
        "bytes_args": [{"index": 0, "data": "AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA"}],
        "resources": [],
        "pointer_fixups": [],
        "icb_fixups": [{"in": "bytes", "index": 0, "offset": 0, "icb": "0xicb1", "descriptor": _valid_desc()}],
        "pso_fixups": [{"in": "bytes", "index": 0, "offset": 8, "pso": "0xpso1"}],
        "icb_pipelines": {
            "0xpso1": {
                "kernel": "target_buggy",
                "library_kind": "source",
                "source": None,
                "source_blob": blob_id.hex(),
                "compile_options": {},
                "function_constants": {},
                "pipeline_options": {"supportIndirectCommandBuffers": True},
            }
        },
        "icb_resources": [{"icb": "0xicb1", "usage": 3, "descriptor": _valid_desc()}],
        "origin": "rec:pid=1",
        "seq": 0,
        "command_buffer": 1,
        "pid": 1,
        "epoch": 1,
        "fmt": 2,
    }
    exec_line = _make_icb_exec(seq=1, cb=1).to_dict()
    exec_line["fmt"] = 2
    rec.write_text(json.dumps(prod_line) + "\n" + json.dumps(exec_line) + "\n")

    ds = read_dispatches(rec)
    assert len(ds) == 2
    assert ds[0].extra["icb_pipelines"]["0xpso1"]["source"] == _TARGET_SRC
    assert ds[1].dispatch_kind == "icb_exec"
    spec, why = parse_icb_exec(ds[1])
    assert spec is not None and why == ""

    rep = validate(rec)
    assert rep.n_problems == 0, rep.problems
    assert rep.gaps == [], rep.gaps


def test_assess_icb_chain_exactness_and_zero_fp_gating():
    prod = _make_producer()
    chain = IcbChainState(producers=[prod], exact=True)
    cons = _make_icb_exec()

    # Exact chain -> replayable and exact
    replayable, exact, kernels, preserve, why = assess_icb_chain(
        chain, cons, {}, True, trace_ok=True, last_key_before=prod.key, blits_since_prev=[],
    )
    assert replayable is True and exact is True and kernels == {"target_buggy"} and preserve == set() and why == ""

    # Missing producer -> not-replayable
    r0, e0, _, _, _ = assess_icb_chain(None, cons, {}, True)
    assert not r0 and not e0
    r1, e1, _, _, _ = assess_icb_chain(IcbChainState(), cons, {}, True)
    assert not r1 and not e1

    # Missing target pipeline code -> not-replayable
    p_nocode = _make_producer(target_spec={"kernel": "t", "library_kind": "unknown"})
    r2, _, _, _, _ = assess_icb_chain(IcbChainState(producers=[p_nocode]), cons, {}, True)
    assert not r2

    # Unsupported target pipeline -> not-replayable
    p_unsup = _make_producer(
        target_spec={"kernel": "t", "library_kind": "source", "source": _TARGET_SRC, "note": "linked-functions(unsupported)"}
    )
    r3, _, _, _, _ = assess_icb_chain(IcbChainState(producers=[p_unsup]), cons, {}, True)
    assert not r3

    # Missing indirect range buffer -> not-replayable
    cons_miss_ib = _make_icb_exec(range_val=None, indirect_range={"buffer": "0xmissing", "offset": 0})
    r4, _, _, _, _ = assess_icb_chain(chain, cons_miss_ib, {}, True)
    assert not r4

    # Every gap / inexactness condition must downgrade exact -> False (never CONFIRMED)
    inexact_cases = [
        ("trace_gap", chain, cons, True, False),
        ("chain_gap", IcbChainState(producers=[prod], exact=False, gap_reasons=["lost"]), cons, True, True),
        ("heaps_used", chain, _make_icb_exec(meta_overrides={"heaps_used": True}), True, True),
        ("mixed_cpu_gpu", chain, _make_icb_exec(meta_overrides={"has_cpu_commands": True}), True, True),
        ("post_write_blit", chain, _make_icb_exec(meta_overrides={"post_write_blit": True}), True, True),
        ("icb_copy", chain, _make_icb_exec(meta_overrides={"has_icb_copy": True}), True, True),
        ("changed_before_commit", chain, _make_icb_exec(origin="rec:pid=1 icb_exec(range) icb(changed-before-commit)"), True, True),
        ("prod_inexact", IcbChainState(producers=[_make_producer(inputs_exact=False)]), cons, True, True),
        ("prod_plain_fail", IcbChainState(producers=[_make_producer(plain_ok=False)]), cons, True, True),
        ("prod_unsure", IcbChainState(producers=[_make_producer(sure=False)]), cons, True, True),
        ("prod_atomics", IcbChainState(producers=[_make_producer(uses_atomics=True)]), cons, True, True),
        ("cons_res_inexact_not_immediate", chain, _make_icb_exec(dst_valid=False), False, True),
    ]
    for label, ch, c, c_ex, t_ok in inexact_cases:
        rep_ok, ex_ok, _, _, reason = assess_icb_chain(ch, c, {}, c_ex, trace_ok=t_ok)
        assert rep_ok is True, f"{label}: expected replayable"
        assert ex_ok is False and reason, f"{label}: must NOT be exact (zero-FP rule)"

    # When dst is inexact on consumer ONLY because it came straight from an immediately
    # preceding deterministic exact producer in the same CB with no intervening ops,
    # preserve_producer_bufs carries it safely and keeps exact=True.
    cons_dirty = _make_icb_exec(dst_valid=False)
    rep_p, ex_p, _, pres_p, why_p = assess_icb_chain(
        chain, cons_dirty, {}, False, trace_ok=True, last_key_before=prod.key, blits_since_prev=[],
    )
    assert rep_p is True and ex_p is True and pres_p == {"0xdst1"} and why_p == ""


def test_icb_validation_findings_tier_gating():
    cons = _make_icb_exec()
    msg = (
        'Invalid store in \'device\' or \'constant\' address space at offset 400, '
        'executing compute function: "target_buggy"'
    )
    val_hit = GpuResult(status="validation", validation_messages=[msg])

    # Exact chain + target_buggy in target_kernels -> CONFIRMED oob-write
    fs_conf = icb_validation_findings(cons, val_hit, True, {"target_buggy"})
    assert len(fs_conf) == 1
    assert fs_conf[0].tier == CONFIRMED
    assert fs_conf[0].kind == "oob-write"
    assert fs_conf[0].kernel == "target_buggy"
    assert fs_conf[0].details.get("via") == "icb-gpu-replay"

    # Inexact chain -> MUST downgrade to SUSPECT
    fs_susp = icb_validation_findings(cons, val_hit, False, {"target_buggy"})
    assert len(fs_susp) == 1
    assert fs_susp[0].tier == SUSPECT
    assert fs_susp[0].kind == "oob-write"

    # Function not in target_kernels -> MUST downgrade to SUSPECT
    fs_other = icb_validation_findings(cons, val_hit, True, {"some_other_kernel"})
    assert len(fs_other) == 1
    assert fs_other[0].tier == SUSPECT

    # Clean execution -> 0 findings
    assert icb_validation_findings(cons, GpuResult(status="ok"), True, {"target_buggy"}) == []


def test_cb_waves_keeps_cross_cb_icb_producer_and_consumer_together():
    p = _make_producer(seq=0, cb=1).dispatch
    mid = Dispatch(kernel="other", dispatch_kind="threads", seq=1, command_buffer=2, pid=1, epoch=1)
    c = _make_icb_exec(seq=2, cb=3)
    waves = _cb_waves([p, mid, c], events=None)
    assert len(waves) == 1
    assert [d.seq for d in waves[0]] == [0, 1, 2]


# --------------------------------------------------------------------------- live GPU ObjC++ test

_OBJCPP_ICB_SRC = r"""
#import <Foundation/Foundation.h>
#import <Metal/Metal.h>
#include <cstdio>
#include <cstring>
#include <string>

static NSString *const kShaderSrc = @R"MSL(
#include <metal_stdlib>
using namespace metal;

struct ICBArgs {
    command_buffer icb;
    compute_pipeline_state pso;
    device float* dst;
};

kernel void target_buggy(device float* dst [[buffer(0)]], uint tid [[thread_position_in_grid]]) {
    // dst has only 4 floats (16 bytes); writing at tid + 100 is a deterministic OOB write.
    dst[tid + 100] = 42.0f;
}

kernel void target_clean(device float* dst [[buffer(0)]], uint tid [[thread_position_in_grid]]) {
    if (tid < 4) {
        dst[tid] = float(tid + 1);
    }
}

kernel void encode_icb(constant ICBArgs& args [[buffer(0)]], uint tid [[thread_position_in_grid]]) {
    if (tid == 0) {
        compute_command cmd(args.icb, 0);
        cmd.set_compute_pipeline_state(args.pso);
        cmd.set_kernel_buffer(args.dst, 0);
        cmd.concurrent_dispatch_threads(uint3(4, 1, 1), uint3(4, 1, 1));
    }
}

kernel void write_range(device uint* rng [[buffer(0)]], uint tid [[thread_position_in_grid]]) {
    if (tid == 0) {
        rng[0] = 0;
        rng[1] = 1;
    }
}
)MSL";

int main(int argc, const char *argv[]) {
    @autoreleasepool {
        std::string mode = (argc > 1) ? argv[1] : "clean";
        bool crossCB = (argc > 2 && std::string(argv[2]) == "cross-cb");
        bool indirectRange = (argc > 3 && std::string(argv[3]) == "indirect-range");
        bool useArgEnc = (argc > 2 && std::string(argv[2]) == "arg-encoder");

        id<MTLDevice> dev = MTLCreateSystemDefaultDevice();
        if (!dev) { fprintf(stderr, "no Metal device\n"); return 2; }

        NSError *err = nil;
        id<MTLLibrary> lib = [dev newLibraryWithSource:kShaderSrc options:nil error:&err];
        if (!lib) { fprintf(stderr, "compile failed: %s\n", err.localizedDescription.UTF8String); return 3; }

        auto makePSO = [&](NSString *name, BOOL supportICB) -> id<MTLComputePipelineState> {
            MTLComputePipelineDescriptor *desc = [MTLComputePipelineDescriptor new];
            desc.computeFunction = [lib newFunctionWithName:name];
            desc.supportIndirectCommandBuffers = supportICB;
            NSError *pe = nil;
            id<MTLComputePipelineState> p = [dev newComputePipelineStateWithDescriptor:desc options:0 reflection:nil error:&pe];
            if (!p) { fprintf(stderr, "pso %s failed: %s\n", name.UTF8String, pe.localizedDescription.UTF8String); }
            return p;
        };

        id<MTLComputePipelineState> psoEncode = makePSO(@"encode_icb", NO);
        id<MTLComputePipelineState> psoRange = makePSO(@"write_range", NO);
        NSString *targetName = (mode == "buggy") ? @"target_buggy" : @"target_clean";
        id<MTLComputePipelineState> psoTarget = makePSO(targetName, YES);
        if (!psoEncode || !psoRange || !psoTarget) return 4;

        MTLIndirectCommandBufferDescriptor *icbd = [MTLIndirectCommandBufferDescriptor new];
        icbd.commandTypes = MTLIndirectCommandTypeConcurrentDispatchThreads;
        icbd.inheritBuffers = NO;
        icbd.inheritPipelineState = NO;
        icbd.maxKernelBufferBindCount = 4;
        id<MTLIndirectCommandBuffer> icb = [dev newIndirectCommandBufferWithDescriptor:icbd
                                                                       maxCommandCount:4
                                                                               options:MTLResourceStorageModeShared];
        if (!icb) { fprintf(stderr, "icb alloc failed\n"); return 5; }

        id<MTLBuffer> dst = [dev newBufferWithLength:16 options:MTLResourceStorageModeShared];
        memset(dst.contents, 0, 16);
        id<MTLBuffer> rngBuf = [dev newBufferWithLength:8 options:MTLResourceStorageModeShared];
        memset(rngBuf.contents, 0, 8);

        struct HostICBArgs {
            uint64_t icbId;
            uint64_t psoId;
            uint64_t dstAddr;
        };
        HostICBArgs args;
        args.icbId = icb.gpuResourceID._impl;
        args.psoId = psoTarget.gpuResourceID._impl;
        args.dstAddr = dst.gpuAddress;

        id<MTLBuffer> argBuf = nil;
        if (useArgEnc) {
            id<MTLFunction> fnEnc = [lib newFunctionWithName:@"encode_icb"];
            id<MTLArgumentEncoder> ae = [fnEnc newArgumentEncoderWithBufferIndex:0];
            argBuf = [dev newBufferWithLength:ae.encodedLength options:MTLResourceStorageModeShared];
            [ae setArgumentBuffer:argBuf offset:0];
            [ae setIndirectCommandBuffer:icb atIndex:0];
            [ae setComputePipelineState:psoTarget atIndex:1];
            [ae setBuffer:dst offset:0 atIndex:2];
        }

        id<MTLCommandQueue> q = [dev newCommandQueue];
        id<MTLCommandBuffer> cb1 = [q commandBuffer];

        // Compute Encoder 1: Kernel 1 populates the ICB on the GPU.
        id<MTLComputeCommandEncoder> enc1 = [cb1 computeCommandEncoder];
        [enc1 setComputePipelineState:psoEncode];
        if (useArgEnc) {
            [enc1 setBuffer:argBuf offset:0 atIndex:0];
        } else {
            [enc1 setBytes:&args length:sizeof(args) atIndex:0];
        }
        [enc1 useResource:icb usage:MTLResourceUsageRead | MTLResourceUsageWrite];
        [enc1 dispatchThreads:MTLSizeMake(1, 1, 1) threadsPerThreadgroup:MTLSizeMake(1, 1, 1)];
        [enc1 endEncoding];

        id<MTLCommandBuffer> cbExec = cb1;
        if (crossCB) {
            [cb1 commit];
            [cb1 waitUntilCompleted];
            cbExec = [q commandBuffer];
        }

        if (indirectRange) {
            id<MTLComputeCommandEncoder> encR = [cbExec computeCommandEncoder];
            [encR setComputePipelineState:psoRange];
            [encR setBuffer:rngBuf offset:0 atIndex:0];
            [encR dispatchThreads:MTLSizeMake(1, 1, 1) threadsPerThreadgroup:MTLSizeMake(1, 1, 1)];
            [encR endEncoding];
        }

        // Compute Encoder 2: Execute the GPU-written ICB.
        id<MTLComputeCommandEncoder> enc2 = [cbExec computeCommandEncoder];
        [enc2 useResource:dst usage:MTLResourceUsageRead | MTLResourceUsageWrite];
        if (indirectRange) {
            [enc2 executeCommandsInBuffer:icb indirectBuffer:rngBuf indirectBufferOffset:0];
        } else {
            [enc2 executeCommandsInBuffer:icb withRange:NSMakeRange(0, 1)];
        }
        [enc2 endEncoding];

        [cbExec commit];
        [cbExec waitUntilCompleted];

        const float *out = (const float *)dst.contents;
        printf("mode=%s out=%.1f %.1f %.1f %.1f\n", mode.c_str(), out[0], out[1], out[2], out[3]);
        return 0;
    }
}
"""


def _compile_objc_icb_binary(tmp_path: Path) -> Path:
    src = tmp_path / "gpu_icb_prog.mm"
    bin_path = tmp_path / "gpu_icb_prog"
    src.write_text(_OBJCPP_ICB_SRC)
    subprocess.run(
        [
            "clang++",
            "-std=c++17",
            "-x",
            "objective-c++",
            "-fobjc-arc",
            "-framework",
            "Foundation",
            "-framework",
            "Metal",
            str(src),
            "-o",
            str(bin_path),
        ],
        check=True,
        capture_output=True,
        text=True,
        timeout=60,
    )
    return bin_path


@pytest.mark.gpu
def test_live_objc_gpu_written_icb_buggy_and_clean(tmp_path: Path):
    """Compile and record a real ObjC++ Metal program where Compute Kernel 1 populates an
    MTLIndirectCommandBuffer on the GPU and Compute Encoder 2 executes it via
    executeCommandsInBuffer:withRange:. Stage A chained replay must report CONFIRMED oob-write
    on the buggy variant and 0 findings on the clean variant."""
    bin_path = _compile_objc_icb_binary(tmp_path)

    # 1) Buggy variant
    rec_bug = tmp_path / "buggy.jsonl"
    ds_bug = record([str(bin_path), "buggy"], rec_bug)
    assert [d.dispatch_kind for d in ds_bug] == ["threads", "icb_exec"]
    assert ds_bug[0].kernel == "encode_icb"
    assert ds_bug[0].extra.get("icb_fixups")
    assert ds_bug[0].extra.get("pso_fixups")
    assert "target_buggy" in [v["kernel"] for v in (ds_bug[0].extra.get("icb_pipelines") or {}).values()]
    spec_bug, why_bug = parse_icb_exec(ds_bug[1])
    assert spec_bug is not None and why_bug == ""

    rep_bug = validate(rec_bug)
    assert rep_bug.n_problems == 0, rep_bug.problems
    assert rep_bug.gaps == [], rep_bug.gaps

    events_bug = load_traces(Path(f"{rec_bug}.events.jsonl"))
    for w in (1, 2):
        chks = check_dispatches(ds_bug, events=events_bug, workers=w, plain_isolate=False)
        icb_chks = [c for c in chks if c.dispatch.dispatch_kind == "icb_exec"]
        assert len(icb_chks) == 1
        ic = icb_chks[0]
        assert ic.inputs_exact is True, f"workers={w}: expected exact ICB chain"
        assert ic.status == "validation", f"workers={w}: got status={ic.status} err={ic.error}"
        confirmed_oob = [f for f in ic.findings if f.tier == CONFIRMED and f.kind == "oob-write"]
        assert len(confirmed_oob) == 1, f"workers={w}: findings={ic.findings}"
        assert confirmed_oob[0].kernel == "target_buggy"

    # 2) Clean variant
    rec_clean = tmp_path / "clean.jsonl"
    ds_clean = record([str(bin_path), "clean"], rec_clean)
    assert [d.dispatch_kind for d in ds_clean] == ["threads", "icb_exec"]
    rep_clean = validate(rec_clean)
    assert rep_clean.n_problems == 0, rep_clean.problems
    assert rep_clean.gaps == [], rep_clean.gaps

    events_clean = load_traces(Path(f"{rec_clean}.events.jsonl"))
    chks_clean = check_dispatches(ds_clean, events=events_clean, workers=1, plain_isolate=False)
    icb_clean = [c for c in chks_clean if c.dispatch.dispatch_kind == "icb_exec"]
    assert len(icb_clean) == 1
    assert icb_clean[0].inputs_exact is True
    assert icb_clean[0].status == "ok", f"got status={icb_clean[0].status} err={icb_clean[0].error}"
    all_findings = [f for c in chks_clean for f in c.findings]
    assert all_findings == [], f"expected 0 findings on clean variant, got {all_findings}"


@pytest.mark.gpu
def test_live_objc_gpu_written_icb_cross_cb_and_indirect_range(tmp_path: Path):
    """Cross-command-buffer GPU-written ICB (producer in CB 1, GPU-written indirect range +
    executeCommandsInBuffer:indirectBuffer:indirectBufferOffset: in CB 2): CONFIRMED oob-write
    on buggy variant, 0 findings on clean variant."""
    bin_path = _compile_objc_icb_binary(tmp_path)

    # Buggy cross-CB + indirect range
    rec_bug = tmp_path / "cross_buggy.jsonl"
    ds_bug = record([str(bin_path), "buggy", "cross-cb", "indirect-range"], rec_bug)
    assert [d.dispatch_kind for d in ds_bug] == ["threads", "threads", "icb_exec"]
    spec_bug, why_bug = parse_icb_exec(ds_bug[2])
    assert spec_bug is not None and why_bug == ""
    assert spec_bug.range is None and spec_bug.indirect_range is not None

    rep_bug = validate(rec_bug)
    assert rep_bug.n_problems == 0, rep_bug.problems
    assert rep_bug.gaps == [], rep_bug.gaps

    events_bug = load_traces(Path(f"{rec_bug}.events.jsonl"))
    chks_bug = check_dispatches(ds_bug, events=events_bug, workers=2, plain_isolate=False)
    ic = [c for c in chks_bug if c.dispatch.dispatch_kind == "icb_exec"][0]
    assert ic.inputs_exact is True
    assert ic.status == "validation", f"got status={ic.status} err={ic.error}"
    confirmed_oob = [f for f in ic.findings if f.tier == CONFIRMED and f.kind == "oob-write"]
    assert len(confirmed_oob) == 1
    assert confirmed_oob[0].kernel == "target_buggy"

    # Clean cross-CB + indirect range
    rec_clean = tmp_path / "cross_clean.jsonl"
    ds_clean = record([str(bin_path), "clean", "cross-cb", "indirect-range"], rec_clean)
    events_clean = load_traces(Path(f"{rec_clean}.events.jsonl"))
    chks_clean = check_dispatches(ds_clean, events=events_clean, workers=2, plain_isolate=False)
    ic_clean = [c for c in chks_clean if c.dispatch.dispatch_kind == "icb_exec"][0]
    assert ic_clean.inputs_exact is True
    assert ic_clean.status == "ok", f"got status={ic_clean.status} err={ic_clean.error}"
    assert [f for c in chks_clean for f in c.findings] == []


@pytest.mark.gpu
def test_live_objc_gpu_written_icb_via_argument_encoder(tmp_path: Path):
    """GPU-written ICB encoded via MTLArgumentEncoder into an MTLBuffer argument buffer."""
    bin_path = _compile_objc_icb_binary(tmp_path)

    rec_bug = tmp_path / "argenc_buggy.jsonl"
    ds_bug = record([str(bin_path), "buggy", "arg-encoder"], rec_bug)
    assert [d.dispatch_kind for d in ds_bug] == ["threads", "icb_exec"]
    assert ds_bug[0].extra.get("icb_fixups")
    assert ds_bug[0].extra["icb_fixups"][0]["in"] == "buffer"
    rep_bug = validate(rec_bug)
    assert rep_bug.n_problems == 0 and rep_bug.gaps == []

    events_bug = load_traces(Path(f"{rec_bug}.events.jsonl"))
    chks_bug = check_dispatches(ds_bug, events=events_bug, workers=1, plain_isolate=False)
    ic = [c for c in chks_bug if c.dispatch.dispatch_kind == "icb_exec"][0]
    assert ic.inputs_exact is True and ic.status == "validation"
    confirmed_oob = [f for f in ic.findings if f.tier == CONFIRMED and f.kind == "oob-write"]
    assert len(confirmed_oob) == 1 and confirmed_oob[0].kernel == "target_buggy"

    rec_clean = tmp_path / "argenc_clean.jsonl"
    ds_clean = record([str(bin_path), "clean", "arg-encoder"], rec_clean)
    events_clean = load_traces(Path(f"{rec_clean}.events.jsonl"))
    chks_clean = check_dispatches(ds_clean, events=events_clean, workers=1, plain_isolate=False)
    ic_c = [c for c in chks_clean if c.dispatch.dispatch_kind == "icb_exec"][0]
    assert ic_c.inputs_exact is True and ic_c.status == "ok"
    assert [f for c in chks_clean for f in c.findings] == []
