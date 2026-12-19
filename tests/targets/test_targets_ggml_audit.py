"""ggml Metal supports_op audit (airlean/targets/ggml_audit): case generator, classifier,
deduplication and known-bug labelling without a GPU or llama.cpp; one slow end-to-end run when a
llama.cpp b13115 checkout with a Metal build is available."""
from __future__ import annotations

import json
import os
from pathlib import Path

import pytest

from airlean.paths import ggml_src
from airlean.targets.ggml_audit import cases as C
from airlean.targets.ggml_audit.cases import Case, Src, parse_spec
from airlean.targets.ggml_audit.classify import (Outcome, classify, dedupe, dedupe_key,
                                                 parse_generic_tolerances, parse_stream, tolerance)
from airlean.targets.ggml_audit.known import KNOWN_IDS, label

# ------------------------------------------------------------------ generator


def test_spec_roundtrip_and_format():
    c = Case("POOL_2D", (Src("f32", (9, 8, 3), "p12"),), ("max", 3, 3, 2, 2, 1, 1))
    assert c.spec() == "POOL_2D:max,3,3,2,2,1,1|f32:9x8x3x1:p12"
    c2 = Case("FLASH_ATTN_EXT", (Src("f32", (64, 7, 4, 1)), Src("f16", (64, 32, 4, 1)), Src("f16", (64, 32, 4, 1)),
                                 None), (0.125, 0.0, 0.0))
    assert "|-" in c2.spec()
    for x in (c, c2, Case("MUL_MAT_ID", (Src("f32", (64, 16, 8)), Src("f32", (64, 1, 33)),
                                         Src("i32", (3, 33), "c", "i8")))):
        assert parse_spec(x.spec()).spec() == x.spec()
    assert parse_spec("ROPE:64,8,21,21,21,0|f32:64x4x5x1:c|i32:20x1x1x1:c:s|-").params == (64, 8, 21, 21, 21, 0)


def test_generator_is_deterministic_unique_and_valid():
    a = C.generate()
    b = C.generate()
    assert [c.spec() for c in a] == [c.spec() for c in b]
    specs = [c.spec() for c in a]
    assert len(specs) == len(set(specs)) > 3000
    fams = {c.family for c in a}
    assert {"rowwise", "unary", "binary", "mul_mat", "mul_mat_id", "fa", "rope", "conv", "ssm", "rwkv",
            "boundary"} <= fams
    for c in a:
        for s in c.srcs:
            if s is None:
                continue
            assert s.layout in C.LAYOUTS + ("cwhn", "cwhnk") or C.big_layout(s.layout) is not None, c.spec()
            if s.type in C.BLOCK:
                assert s.layout != "t", c.spec()               # block types cannot be transposed
                assert s.ne[0] % C.BLOCK[s.type] == 0, c.spec()
        # constructors that assert contiguity only get contiguous layouts
        if c.op in ("TRI", "PAD_REFLECT_1D", "TIMESTEP_EMBEDDING", "RWKV_WKV6", "RWKV_WKV7", "SOLVE_TRI",
                    "COL2IM_1D", "ACC"):
            assert c.srcs[0].layout in ("c", "off"), c.spec()
        if c.op == "ARGMAX":
            assert c.srcs[0].ne[2] == c.srcs[0].ne[3] == 1
        assert C.within_budget(c) or c.family == "boundary"


def test_large_offset_layouts_parse():
    assert C.big_layout("b2_2147483680") == ("b", 2, 2147483680)
    assert C.big_layout("o4294967312") == ("o", 0, 4294967312)
    assert C.big_layout("c") is None and C.big_layout("b4_16") is None and C.big_layout("off") is None
    assert C.is_noncontig("b1_64") and not C.is_noncontig("o64") and C.is_noncontig("p12")
    c = parse_spec("MUL_MAT|q8_0:64x3x1x1:b1_2147483920:g5|f32:64x1x1x1:c:g5")
    assert c.layout_class() == "src0:nc"
    assert C.span_bytes(c.srcs[0]) == 2 * 2147483920 + 68
    assert C.span_bytes(parse_spec("GET_ROWS|f16:64x3x1x1:o4294967312|i32:5x1x1x1:c:i3").srcs[0]) == 4294967312 + 384
    # a stride crosses 2^32 at the last slice and 2^31 at a middle one; the control stays below 2^31
    for t, ne, D in (("f16", (64, 3, 1, 1), 1), ("q8_0", (64, 4, 3, 1), 2), ("q4_K", (256, 33, 1, 1), 1),
                     ("f32", (10, 9, 3, 3), 3)):
        nt, nc = C.big_stride(t, ne, D, True), C.big_stride(t, ne, D, False)
        A = C._align(t)
        assert nt % A == 0 and nc % A == 0 and A % 16 == 0 and A % C.TYPE_SIZE[t] == 0
        starts = [i * nt for i in range(ne[D])]
        assert starts[-1] >= C.TWO32 and any(C.TWO31 <= x < C.TWO32 for x in starts)
        blk = C._block_bytes(t, ne, D)
        assert (ne[D] - 1) * nc + blk <= C.TWO31 - 64 and nc >= blk
    # offsets are type-aligned; the oN trigger starts past 2^32
    for t in ("f32", "q8_0", "q4_0", "q4_K"):
        o = C.big_offset(t, 4096, True)
        assert o > C.TWO32 and o % C._align(t) == 0
    # known-signature helpers see the strided row of a bD_N source
    from airlean.targets.ggml_audit.known import row_stride_bytes
    assert row_stride_bytes(Src("f16", (64, 3, 1, 1), "b1_2147483906")) == 2147483906
    assert row_stride_bytes(Src("f16", (64, 3, 2, 1), "b2_2147483904")) == 128
    assert row_stride_bytes(Src("f16", (64, 3, 1, 1), "o4294967312")) == 128


def test_large_offset_family_pairs_triggers_with_controls():
    lo = C.generate(families=["large-offset"])
    assert len(lo) > 500 and len(lo) % 2 == 0
    ops = {c.op for c in lo}
    assert {"MUL_MAT", "MUL_MAT_ID", "GET_ROWS", "SET_ROWS", "CPY", "CPY_INTO", "FLASH_ATTN_EXT", "ROPE",
            "ADD", "SOFT_MAX", "CONCAT", "CONV_2D"} <= ops
    # generate() deduplicates: rebuild the pairs from the family itself
    fam = C._large_offset_cases()
    for trig, ctl in zip(fam[0::2], fam[1::2]):
        assert C.is_large_offset_trigger(trig) and not C.is_large_offset_trigger(ctl), trig.spec()
        assert C.control_of(trig).spec() == ctl.spec()
        cc = C.control_of(ctl)                                         # idempotent (None: dense)
        assert cc is None or cc.spec() == ctl.spec()
        spans_t = [C.span_bytes(s) for s in trig.srcs if s is not None]
        spans_c = [C.span_bytes(s) for s in ctl.srcs if s is not None]
        assert max(spans_t) > (C.TWO31 if "dense" in trig.note else C.TWO32), trig.spec()
        assert max(spans_c) < C.TWO31, trig.spec()
        assert sum(spans_t) < 9 << 30                                  # virtual size; only the view is mapped
        assert C.within_budget(trig) and C.within_budget(ctl)
        assert C.resident_bytes(trig) <= C.LARGE_BUDGET
        for s in trig.srcs:
            if s is not None and C.big_layout(s.layout) and s.type in C.BLOCK:
                assert s.ne[0] % C.BLOCK[s.type] == 0
    assert C.control_of(parse_spec("MUL_MAT|f32:64x3x1x1:c|f32:64x1x1x1:c")) is None
    # dense: the table is cut below 2^31, its index fill and the mask over its rows follow it
    g = C.control_of(parse_spec("GET_ROWS|f16:4096x524416x1x1:c:g5|i32:8x1x1x1:c:e524416"))
    assert g.spec() == "GET_ROWS|f16:4096x262016x1x1:c:g5|i32:8x1x1x1:c:e262016"
    fa = C.control_of(parse_spec("FLASH_ATTN_EXT:0.125,0.0,0.0|f32:64x1x1x1:c|f16:64x16785408x1x1:c|"
                                 "f16:64x16785408x1x1:c|f16:16785408x1x1x1:c:m"))
    assert [s.ne[:2] for s in fa.srcs] == [(64, 1), (64, 16769024), (64, 16769024), (16769024, 1)]
    dense = [c for c in fam if "dense" in c.note]
    assert {c.op for c in dense} >= {"MUL_MAT", "GET_ROWS", "MUL_MAT_ID", "FLASH_ATTN_EXT"}
    assert not C.is_large_offset_trigger(parse_spec("MUL_MAT|f32:64x3x1x1:pad|f32:64x1x1x1:c"))


def test_generator_covers_layouts_odd_sizes_and_head_sizes():
    a = C.generate()
    lays = {s.layout for c in a for s in c.srcs if s is not None}
    assert set(C.LAYOUTS) <= lays
    # non-contiguous src0 and src1 separately
    assert any(c.op == "MUL_MAT" and c.layout_class() == "src0:nc" for c in a)
    assert any(c.op == "MUL_MAT" and c.layout_class() == "src1:nc" for c in a)
    # odd head sizes for RWKV, odd row length for the row ops, generic 2^15 / 2^16 / 2^20 boundaries
    assert {c.srcs[0].ne[0] for c in a if c.op == "RWKV_WKV6"} >= {16, 32, 64, 128}
    assert any(c.op == "SOFT_MAX" and c.srcs[0].ne[0] == 1025 for c in a)
    # every kernel weight type ggml-metal has for depthwise conv (bf16 since b13171)
    assert {c.srcs[0].type for c in a if c.op == "CONV_2D_DW" and c.family == "conv"} == {"f32", "f16", "bf16"}
    # ... and its channels-last (tiled) kernels, picked by an input whose channels are innermost,
    # with more channels than one threadgroup holds
    cl = [c for c in a if c.op == "CONV_2D_DW" and c.srcs[1].layout == "cwhn"]
    assert {c.srcs[0].type for c in cl} == {"f32", "f16", "bf16"}
    assert any(c.srcs[1].ne[2] > 256 for c in cl)
    assert C.is_noncontig("cwhn") and C.layouts_for("f32") == C.LAYOUTS     # not spread over other ops
    # GATED_DELTA_NET head sizes beyond the instantiated kernels (32, 64, 128), scalar and KDA gates
    gdn = [c for c in a if c.op == "GATED_DELTA_NET"]
    assert {c.srcs[2].ne[0] for c in gdn} >= {32, 64, 96, 128, 256}
    assert any(c.srcs[3].ne[0] == c.srcs[2].ne[0] > 1 for c in gdn)
    b = [c for c in a if c.family == "boundary"]
    assert any(c.srcs[0].ne[1] == 65537 for c in b)
    assert any(c.srcs[0].ne[0] == 32769 for c in b)
    assert any(c.op == "CUMSUM" and c.srcs[0].ne[0] == 1048577 for c in b)
    # shape-derived launch limits: a case at the limit and one just past it
    ll = {(c.op, c.srcs[0].type, c.srcs[0].ne[:2]) for c in a if c.family == "launch-limit"}
    for t in ("f32", "f16"):
        assert {("CONV_TRANSPOSE_2D", t, (32, 32)), ("CONV_TRANSPOSE_2D", t, (33, 32))} <= ll
    assert {("SOLVE_TRI", "f32", (2048, 2048)), ("SOLVE_TRI", "f32", (2049, 2049))} <= ll


def test_layout_class_and_budget():
    c = Case("ADD", (Src("f32", (7, 5, 3, 2), "off"), Src("f32", (7, 5, 3, 2), "p12")))
    assert c.layout_class() == "src1:nc"
    assert Case("ADD", (Src("f32", (7, 5)), Src("f32", (7, 5)))).layout_class() == "contig"
    assert not C.within_budget(Case("SUM", (Src("f32", (1 << 30, 1)),)))
    assert C.within_budget(Case("MUL_MAT", (Src("f32", (64, 3, 32768)), Src("f32", (64, 16, 32768)))))


METAL_SNIPPET = """
static int ggml_metal_op_cumsum(ggml_metal_op_t ctx, int idx) {
    GGML_ASSERT(ne00 <= nth*nth);
}
int ggml_metal_op_flash_attn_ext(ggml_metal_op_t ctx, int idx) {
    GGML_ASSERT(ne00 % 4 == 0);
    GGML_ASSERT(ne01 < 65536);
    // GGML_ASSERT(ne01 < 7);
}
ggml_metal_pipeline_with_params ggml_metal_library_get_pipeline_mul_mm(ggml_metal_library_t lib, const ggml_tensor * op) {
    GGML_ASSERT(op->src[1]->ne[2] <= INT16_MAX && op->src[1]->ne[3] <= INT16_MAX);
}
ggml_metal_pipeline_with_params ggml_metal_library_get_pipeline_count_equal(ggml_metal_library_t lib, const ggml_tensor * op) {
    GGML_ASSERT(ggml_nelements(op->src[0]) < (1LL << 31));
}
"""


def test_derive_assert_bounds():
    b = C.derive_assert_bounds(METAL_SNIPPET, "ggml-metal-x.cpp")
    got = {(x.op, x.var, x.limit) for x in b}
    assert ("CUMSUM", "ne00", 1 << 20) in got
    assert ("FLASH_ATTN_EXT", "ne01", 65535) in got
    assert ("MUL_MAT", "ne12", 32767) in got and ("MUL_MAT", "ne13", 32767) in got
    assert not any(x.limit == 6 for x in b)                      # commented-out assert ignored
    assert not any("% 4" in x.expr for x in b)                   # no upper bound
    cases = C.generate(b, families=["boundary"])
    mm = [c for c in cases if c.op == "MUL_MAT"]
    assert any(s.ne[2] == 32768 for c in mm for s in c.srcs[1:2])
    assert any(s.ne[2] == 32767 for c in mm for s in c.srcs[1:2])
    assert any(s.ne[3] == 32768 for c in mm for s in c.srcs[1:2])
    assert any(c.op == "FLASH_ATTN_EXT" and c.srcs[0].ne[1] == 65536 for c in cases)
    assert any(c.op == "CUMSUM" and c.srcs[0].ne[0] == (1 << 20) + 1 for c in cases)
    gaps = dict((x.var, why) for x, why in C.bound_gaps(b))
    assert "memory budget" in gaps["ggml_nelements(op->src[0])"]


PRED_OPS = """
ggml_metal_pipeline_with_params ggml_metal_library_get_pipeline_argmax(ggml_metal_library_t lib, const ggml_tensor * op) {
    GGML_ASSERT(op->src[0]->type == GGML_TYPE_F32);
    GGML_ASSERT(ggml_is_contiguous_1(op->src[0]));
}
int ggml_metal_op_norm(ggml_metal_op_t ctx, int idx) {
    GGML_ASSERT(ggml_is_contiguous_rows(op->src[0]) && ne00 % 4 == 0);
    GGML_ASSERT(!ggml_is_contiguous(op->src[1]) || ggml_is_contiguous_1(op->src[1]));
}
"""
PRED_SUPPORTS = """
bool ggml_metal_device_supports_op(ggml_metal_device_t dev, const struct ggml_tensor * op) {
    switch (op->op) {
        case GGML_OP_ARGMAX:
            return has_simdgroup_reduction;
        case GGML_OP_NORM:
        case GGML_OP_RMS_NORM:
            return has_simdgroup_reduction && (ggml_is_contiguous(op->src[0]));
        default:
            return false;
    }
}
"""


def test_assert_predicates_not_implied_by_supports_op():
    preds = C.derive_assert_predicates(PRED_OPS, "ggml-metal-x.cpp")
    assert {(p.op, p.src, p.pred) for p in preds} == {
        ("ARGMAX", 0, "ggml_is_contiguous_1"), ("NORM", 0, "ggml_is_contiguous_rows")}
    sup = C.supports_op_cases(PRED_SUPPORTS)
    assert "ggml_is_contiguous(op->src[0])" in sup["NORM"] and sup["NORM"] == sup["RMS_NORM"]
    gaps = C.predicate_gaps(preds, sup)       # NORM: contiguous implies contiguous rows
    assert [(g.op, g.line) for g in gaps] == [("ARGMAX", 4)]
    cases = C.generate(families=["predicate"], gaps=gaps)
    assert {c.srcs[0].layout for c in cases} == {"p12", "t"} and {c.op for c in cases} == {"ARGMAX"}
    assert all(c.note == "ggml-metal-x.cpp:4 ggml_is_contiguous_1(op->src[0])" for c in cases)


# ------------------------------------------------------------------ classifier


def _stream(spec, *body):
    return [f"BEGIN 0 {spec}"] + list(body)


def _cmp(nmse=0.0, nan=0, inf=0):
    return {"n": 10, "nmse": nmse, "maxabs": 0.0, "nbad": 0, "nan_mismatch": nan, "inf_mismatch": inf,
            "nan_both": 0, "first": None, "ref_at_first": None, "val_at_first": None}


def _ran(m=None, ref=None, gm=0, gc=0, mrs=None, rrs=None):
    r = {"i": 0, "status": "ran", "out_type": "f32", "out_ne": [10, 1, 1, 1], "mtl_vs_cpu": m or _cmp(),
         "mtl_vs_cpu_rowsorted": mrs or m or _cmp(), "cpu_vs_cpuref": ref, "cpu_vs_cpuref_rowsorted": rrs or ref,
         "guard_bytes": 16384, "guard_cpu": gc, "guard_cpuref": 0, "guard_mtl": gm}
    return "RESULT " + json.dumps(r)


def _one(spec, *body, debug=False):
    recs = parse_stream(_stream(spec, *body), debug_layer=debug)
    assert len(recs) == 1
    return recs[0]


def test_parse_stream_and_crash_abort():
    spec = "SUM|f16:7x5x3x2:c"
    lines = ["noise", "BEGIN 0 SUM|f32:7x5x3x2:c", "PHASE build", "PHASE cpu", "PHASE mtl", "PHASE compare",
             _ran().replace('"i": 0', '"i": 0'), f"BEGIN 1 {spec}", "PHASE build", "PHASE cpu", "PHASE mtl",
             "LOG ggml_metal_library_compile_pipeline: kernel not found in any metal library: "
             "base = 'kernel_op_sum_f16', name = 'kernel_op_sum_f16'",
             "CRASH_SIG 11", "CRASH_BT 0   harness 0x1 on_signal + 1",
             "CRASH_BT 2   libggml-metal.0.dylib 0x0000000102 ggml_metal_op_sum + 120"]
    recs = parse_stream(lines)
    assert [r.index for r in recs] == [0, 1]
    assert classify(recs[0]).kind == "ok"
    o = classify(recs[1])
    assert o.kind == "crash" and o.reported
    assert o.location == "kernel_op_sum_f16"
    assert "ggml_metal_op_sum" in o.detail
    a = classify(_one("SSM_CONV|f32:11x64x2x1:s2|f32:4x64x1x1:c", "PHASE build", "PHASE cpu", "PHASE cpuref",
                      'CPUCHECK {"cpu_vs_cpuref": ' + json.dumps(_cmp()) + ', "guard_cpu": 0, "guard_cpuref": 0}',
                      "PHASE mtl",
                      "ABORT_MSG /x/ggml/src/ggml-metal/ggml-metal-device.cpp:645: "
                      "GGML_ASSERT(ggml_is_contiguous(op->src[0])) failed"))
    assert a.kind == "abort" and a.location == "ggml-metal-device.cpp:645"
    assert "ggml_is_contiguous" in a.detail and a.cpu_consistent is True


def test_classify_non_reported_kinds():
    s = "SUM|f32:7x5x3x2:c"
    assert classify(_one(s, "PHASE build", "ABORT_MSG ggml.c:12: GGML_ASSERT(x) failed")).kind == "invalid"
    assert classify(_one(s, "PHASE build", "SPEC_ERROR unknown op: X")).kind == "invalid"
    assert classify(_one(s, "PHASE build", "PHASE cpu", "ABORT_MSG ops.cpp:1: GGML_ASSERT(y) failed")).kind \
        == "cpu-failure"
    assert classify(_one(s, "PHASE build", 'RESULT {"i":0,"status":"mtl_unsupported","node":"SUM"}')).kind \
        == "mtl-unsupported"
    assert classify(_one(s, "PHASE build", 'RESULT {"i":0,"status":"cpu_unsupported","node":"SUM"}')).kind \
        == "cpu-unsupported"
    r = _one(s, "PHASE build", "PHASE cpu", "PHASE mtl")
    r.timed_out = True
    assert classify(r).kind == "timeout" and not classify(r).reported
    o = classify(_one(s, "PHASE build", "PHASE cpu", "PHASE mtl", "PHASE compare",
                      'RESULT {"i":0,"status":"mtl_fail","why":"compute status -1"}'))
    assert o.kind == "compute-error" and o.reported


def test_resource_failures_are_not_reported():
    # Metal could not allocate the case's buffers (memory pressure, maxBufferLength): not a bug
    s = "SUM|f32:7x5x3x2:c"
    o = classify(_one(s, "PHASE build", "PHASE cpu", "PHASE mtl", "PHASE compare",
                      'RESULT {"i":0,"status":"mtl_fail","why":"buffer allocation failed"}'))
    assert o.kind == "alloc-failure" and not o.reported
    # killed from outside (SIGKILL: jetsam / OOM; the handler cannot catch it): not a crash
    r = _one(s, "PHASE build", "PHASE cpu", "PHASE mtl")
    r.returncode = -9
    assert classify(r).kind == "killed" and not classify(r).reported
    # a death by a signal the harness reports (SIGSEGV) or SIGABRT from Metal stays a crash
    r = _one(s, "PHASE build", "PHASE cpu", "PHASE mtl", "CRASH_SIG 11")
    r.returncode = -11
    assert classify(r).kind == "crash"
    r = _one(s, "PHASE build", "PHASE cpu", "PHASE mtl")
    r.returncode = -6
    assert classify(r).kind == "crash" and classify(r).location == "signal 6"


def test_wrong_output_needs_cpu_consistency_and_tolerance():
    nc = "DIAG|f32:9x1x3x1:p12"
    ok_ref = _cmp(0.0)
    # Metal differs, CPU consistent -> wrong; guard overwritten too
    o = classify(_one(nc, "PHASE compare", _ran(m=_cmp(1e-2), ref=ok_ref, gm=64)))
    assert o.kind == "wrong" and o.location == "wrong-output+stray-write"
    # CPU on the strided layout differs from CPU on contiguous copies -> not reported
    o = classify(_one(nc, "PHASE compare", _ran(m=_cmp(1e-2), ref=_cmp(1e-3))))
    assert o.kind == "cpu-inconsistent" and not o.reported
    # CPU writes past its own output -> not reported either
    assert classify(_one(nc, "PHASE compare", _ran(m=_cmp(1e-2), ref=ok_ref, gc=8))).kind == "cpu-inconsistent"
    # NaN pattern mismatch counts regardless of NMSE
    assert classify(_one(nc, "PHASE compare", _ran(m=_cmp(0.0, nan=1), ref=ok_ref))).kind == "wrong"
    # within the test-backend-ops tolerance: MUL_MAT 5e-4, default 1e-7
    mm = "MUL_MAT|f32:64x7x1x1:c|f32:64x5x1x1:c"
    assert classify(_one(mm, "PHASE compare", _ran(m=_cmp(1e-4)))).kind == "ok"
    assert classify(_one(mm, "PHASE compare", _ran(m=_cmp(1e-3)))).kind == "wrong"
    assert classify(_one("SQR|f32:7x5x1x1:c", "PHASE compare", _ran(m=_cmp(1e-6)))).kind == "wrong"
    # stray write with a correct output
    o = classify(_one("SQR|f32:7x5x1x1:c", "PHASE compare", _ran(gm=4)))
    assert o.kind == "stray-write" and o.reported
    # TOP_K is compared as a set per row
    o = classify(_one("TOP_K:3|f32:7x5x1x1:c:u", "PHASE compare", _ran(m=_cmp(0.5), mrs=_cmp(0.0))))
    assert o.kind == "ok"
    # the CPU left output elements unwritten (still the 0x7f poison) where Metal wrote something:
    # the reference is incomplete, so the difference is no Metal bug
    r = json.loads(_ran(m=_cmp(1.0))[7:])
    o = classify(_one("SQR|f32:7x5x1x1:c", "PHASE compare", "RESULT " + json.dumps(dict(r, cpu_unwritten=3))))
    assert o.kind == "cpu-failure" and not o.reported and "3 output elements" in o.detail


def test_tolerances():
    t = lambda s: tolerance(parse_spec(s))  # noqa: E731
    assert t("MUL_MAT|q4_0:64x7x1x1:c|f32:64x5x1x1:c") == 5e-4
    assert t("SOFT_MAX:1.0,0.0|f32:33x7x1x1:c") == 1e-6
    assert t("SQR|f32:7x5x1x1:c") == 1e-7
    assert t("RWKV_WKV7|f32:64x2x4x1:c") == 5e-3
    assert t("ARGMAX|f32:7x5x1x1:c:u") == 0.0
    assert t("FLASH_ATTN_EXT:0.125,0.0,0.0|f32:64x7x4x1:c|f16:64x40000x4x1:c|f16:64x40000x4x1:c|-") == \
        pytest.approx(1e-3)
    assert t("COL2IM_1D:2,3,1|f16:12x7x1x1:c") == 5e-4
    src = """
struct test_generic_op : public test_case {
     double max_nmse_err() override {
         switch (op) {
         case GGML_OP_MUL_MAT:
         case GGML_OP_CPY:
             return 5e-4;
         case GGML_OP_SOFT_MAX:
             return 1e-6;
         default:
             return 1e-7;
         }
    }
"""
    g = parse_generic_tolerances(src)
    assert g == {"MUL_MAT": 5e-4, "CPY": 5e-4, "SOFT_MAX": 1e-6}
    assert tolerance(parse_spec("CPY:f16|f32:4x1x1x1:c"), g) == 5e-4


# ------------------------------------------------------------------ dedupe and known labels


def _o(spec, kind, loc="", detail="", idx=0, debug=False):
    return Outcome(idx, spec, kind, detail=detail, location=loc, debug_layer=debug)


def test_dedupe():
    a = _o("POOL_2D:max,3,3,2,2,1,1|f32:7x5x3x2:pad", "abort", "ggml-metal-device.cpp:138", idx=3)
    b = _o("POOL_2D:max,3,3,2,2,1,1|f32:7x5x3x2:p12", "abort", "ggml-metal-device.cpp:138", idx=1)
    c = _o("POOL_2D:avg,2,3,1,2,0,1|f32:7x5x3x2:c", "abort", "ggml-metal-device.cpp:138", idx=2)
    d = _o("POOL_2D:max,3,3,2,2,1,1|f32:7x5x3x2:c", "ok", idx=0)
    g = dedupe([a, b, c, d])
    assert len(g) == 2                                  # contig vs src0:nc; the ok case is dropped
    groups = dict(g)
    assert [m.index for m in groups[("POOL_2D", "abort:ggml-metal-device.cpp:138", "contig", "")]] == [2]
    # members in case order; the first one (smallest index) is the representative
    assert g[0][0][2] == "src0:nc"
    assert [m.index for m in groups[("POOL_2D", "abort:ggml-metal-device.cpp:138", "src0:nc", "")]] == [1, 3]
    assert dedupe_key(_o(a.spec, "abort", a.location, debug=True))[3] == "debug-layer"


KNOWN_EXAMPLES = [
    ("DIAG", _o("DIAG|f32:9x1x3x1:p12", "wrong", "wrong-output+stray-write")),
    ("SOLVE_TRI", _o("SOLVE_TRI:1,1,0|f32:2049x2049x1x1:c:d|f32:4x2049x1x1:c", "wrong", "wrong-output")),
    ("SOLVE_TRI", _o("SOLVE_TRI:1,1,0|f32:2048x2048x1x1:c:d|f32:4x2048x1x1:c", "crash", "signal 6", debug=True)),
]


@pytest.mark.parametrize("kid,o", KNOWN_EXAMPLES, ids=[k for k, _ in KNOWN_EXAMPLES])
def test_known_labels(kid, o):
    k = label(o)
    assert k is not None and k.id == kid


def test_known_table_loads_every_bugdb_folder():
    """The table is the inline signatures plus each bug folder's ggml_known.py (airlean/bugdb.py),
    in `pos` order; a folder's signatures carry its id."""
    from airlean import bugdb
    from airlean.targets.ggml_audit.known import KNOWN
    mods = bugdb.modules("ggml_known")
    assert all(k.id == i for i, m in mods for k in m.KNOWN)
    assert set(KNOWN_IDS) == {k for k, _ in KNOWN_EXAMPLES} | {i for i, _ in mods}
    assert [k.pos for k in KNOWN] == sorted(k.pos for k in KNOWN)


def test_known_labels_are_specific():
    # SOLVE_TRI: a crash outside the debug layer, or within the 32 KiB limit, is something else
    assert label(_o("SOLVE_TRI:1,1,0|f32:2048x2048x1x1:c:d|f32:4x2048x1x1:c", "crash", "signal 6")) is None
    assert label(_o("SOLVE_TRI:1,1,0|f32:1024x1024x1x1:c:d|f32:4x1024x1x1:c", "crash", "signal 6", debug=True)) is None
    # at 64 KiB of threadgroup memory a wrong output would be new
    assert label(_o("SOLVE_TRI:1,1,0|f32:2048x2048x1x1:c:d|f32:4x2048x1x1:c", "wrong", "wrong-output")) is None


def test_row_stride_bytes_of_harness_layouts():
    from airlean.targets.ggml_audit.known import row_stride_bytes
    assert row_stride_bytes(parse_spec("MUL_MAT|f16:64x7x1x1:pad|f32:64x1x1x1:c").srcs[0]) == 134
    assert row_stride_bytes(parse_spec("MUL_MAT|f16:64x7x1x1:pad2|f32:64x1x1x1:c").srcs[0]) == 132
    assert row_stride_bytes(parse_spec("MUL_MAT|f16:64x7x3x1:p12|f32:64x1x1x1:c").srcs[0]) == 384
    assert row_stride_bytes(parse_spec("MUL_MAT|f16:64x7x1x1:t|f32:64x1x1x1:c").srcs[0]) is None
    assert row_stride_bytes(parse_spec("MUL_MAT|f16:64x7x3x1:cwhn|f32:64x1x1x1:c").srcs[0]) is None


def test_ggml_cli_dispatches_audit(capsys):
    from airlean.targets import ggml
    assert ggml.main(["audit", "--list", "--families", "rwkv"]) == 0
    out = capsys.readouterr().out.splitlines()
    assert out and all(ln.startswith("rwkv\t") for ln in out)


# ------------------------------------------------------------------ end to end (needs the build)

B13115 = Path(os.environ.get("AIRLEAN_GGML_B13115", str(ggml_src())))


@pytest.mark.slow
@pytest.mark.gpu                   # runs the Metal backend
@pytest.mark.corpus(B13115 / "build" / "bin" / "libggml-metal.dylib")   # AIRLEAN_GGML_B13115
def test_small_audit_on_b13115(tmp_path):
    from airlean.targets.ggml_audit.runner import audit
    res = audit(B13115, B13115 / "build", tmp_path, ops=["DIAG", "SUM", "POOL_2D"], workers=1,
                debug_layer="none", out=tmp_path / "a.jsonl", log=lambda *_: None)
    found = {f["known"] for f in res["findings"]}
    assert "DIAG" in found and res["summary"]["known_missing"] == []    # every known bug of these ops
    assert all(f["confirmed"] for f in res["findings"] if f["known"])
    assert all(f["repro"].split()[1] == "one" for f in res["findings"])
    assert (tmp_path / "a.jsonl").read_text().count('"type": "summary"') == 1


def test_abort_is_reported_even_on_a_layout_the_cpu_mishandles():
    # supports_op accepted the node, then Metal asserted: a bug whatever the CPU gives
    bad = {"cpu_vs_cpuref": _cmp(0.5), "guard_cpu": 0, "guard_cpuref": 0}
    o = classify(_one("ARGSORT:asc|f32:7x5x3x2:t:u", "PHASE build", "PHASE cpu", "PHASE cpuref",
                      "CPUCHECK " + json.dumps(bad), "PHASE mtl",
                      "ABORT_MSG ggml-metal-ops.cpp:6035: GGML_ASSERT(ggml_is_contiguous_rows(op->src[0])) failed"))
    assert o.kind == "abort" and o.reported and o.location == "ggml-metal-ops.cpp:6035"
    assert "CPU result on this layout also differs" in o.detail
    # a crash without an assert on such a layout stays unreported
    o = classify(_one("ARGSORT:asc|f32:7x5x3x2:t:u", "PHASE build", "PHASE cpu", "PHASE cpuref",
                      "CPUCHECK " + json.dumps(bad), "PHASE mtl"))
    assert o.kind == "cpu-inconsistent" and not o.reported


def test_flat_sibling_and_cpu_reference_check():
    from airlean.targets.ggml_audit.classify import cpu_reference_wrong
    c = parse_spec("COUNT_EQUAL|i32:7x5x3x2:c:g3|i32:7x5x3x2:c:g3")
    sib = C.flat_sibling(c)
    assert sib.spec() == "COUNT_EQUAL|i32:210x1x1x1:c:g3|i32:210x1x1x1:c:g3"
    assert C.flat_sibling(parse_spec("COUNT_EQUAL|i32:7x5x3x2:p12:g3|i32:7x5x3x2:c:g3")) is None
    assert C.flat_sibling(parse_spec("SOFT_MAX:1.0,0.0|f32:7x5x3x2:c")) is None      # per-row op
    assert C.flat_sibling(parse_spec("ARGSORT:asc|f32:7x5x3x2:c:u")) is None
    o = _o(c.spec(), "wrong")
    o.metrics = {"cpu_stat": [1, 35.0, 1225.0], "mtl_stat": [1, 63.0, 3969.0]}
    s_ok = _o(sib.spec(), "ok")
    s_ok.metrics = {"cpu_stat": [1, 63.0, 3969.0], "mtl_stat": [1, 63.0, 3969.0]}
    assert cpu_reference_wrong(o, s_ok)                 # CPU changes with the reshape, Metal does not
    s_same = _o(sib.spec(), "ok")
    s_same.metrics = {"cpu_stat": [1, 35.0, 1225.0], "mtl_stat": [1, 35.0, 1225.0]}
    assert not cpu_reference_wrong(o, s_same)           # CPU consistent: Metal is the wrong side


def test_summary_tags_new_aborts_the_cpu_also_mishandles():
    # transposed ARGMAX: the CPU ignores nb00 (silently wrong), Metal asserts; still listed,
    # but not as a plain NEW bug
    from airlean.targets.ggml_audit.runner import format_summary
    f = {"op": "ARGMAX", "kind": "abort", "location": "ggml-metal-device.cpp:1638", "layout_class": "src0:nc",
         "debug_layer": False, "cases": 1, "cpu_consistent": False, "detail": "GGML_ASSERT(...) failed",
         "repro": "harness one 'ARGMAX|f32:7x5x1x1:t:u'", "known": None, "confirmed": True}
    g = dict(f, op="CONV_TRANSPOSE_1D", cpu_consistent=True)
    s = {"cases": 2, "generated": 2, "debug_layer_cases": 0, "counts": {"abort": 2}, "known_found": [],
         "known_missing": [], "new": 2, "skipped": [], "secs": 1.0}
    text = format_summary({"summary": s, "findings": [f, g]})
    assert "[NEW, CPU also mishandles this layout] ARGMAX abort" in text
    assert "[NEW] CONV_TRANSPOSE_1D abort" in text
    assert "new: 2 (1 on a layout the CPU also mishandles)" in text


def test_known_not_seen_lists_only_known_bugs_of_the_cases_that_ran():
    # `--ops CONV_2D_DW` listed every known bug as "not seen", as if each had been fixed; so did
    # `--families large-offset` for bugs whose trigger shapes are in other families
    from airlean.targets.ggml_audit.runner import known_missing
    P = parse_spec
    assert known_missing([], [P("CONV_2D_DW:1,1,1,1,1,1|f32:3x3x1x3:c|f32:10x9x3x2:c")]) == []
    diag, tri = P("DIAG|f32:7x1x3x1:pad"), P("SOLVE_TRI:1,1,0|f32:2049x2049x1x1:c:d|f32:4x2049x1x1:c")
    assert known_missing([{"known": None}], [diag, tri]) == ["SOLVE_TRI", "DIAG"]
    assert known_missing([{"known": "DIAG"}], [diag]) == []
    assert known_missing([], [P("SOLVE_TRI:1,1,0|f32:64x64x1x1:c:d|f32:4x64x1x1:c")]) == []


# ------------------------------------------------------------------ tool failures

def _fake_harness(tmp_path, body: str) -> Path:
    h = tmp_path / "harness"
    h.write_text("#!/bin/sh\n" + body + "\n")
    h.chmod(0o755)
    return h


@pytest.mark.parametrize("body", ["exit 1",                                       # does not start
                                  'echo "BEGIN $3 x"; echo "PHASE build"; echo NO_METAL; exit 4'])
def test_a_harness_that_cannot_run_cases_is_a_tool_failure(tmp_path, body):
    """No case may silently become 'no-result' or 'invalid' (a clean audit) because the harness
    or Metal is missing: the run stops as a tool failure."""
    from airlean.errors import ToolError
    from airlean.targets.ggml_audit.runner import run_cases
    with pytest.raises(ToolError):
        run_cases(_fake_harness(tmp_path, body), ["SUM|f32:7x1x1x1:c"] * 3, tmp_path, "t", workers=2, chunk=1)


def test_a_spec_this_ggml_cannot_parse_is_skipped(tmp_path):
    from airlean.targets.ggml_audit.runner import run_cases
    h = _fake_harness(tmp_path, 'if [ "$3" = 0 ]; then echo "SPEC_ERROR unknown type: mxfp4"; exit 5; fi\n'
                                'echo "BEGIN $3 x"; echo "PHASE build"; echo \'RESULT {"status":"mtl_unsupported"}\'; echo DONE')
    recs = run_cases(h, ["CPY|mxfp4:32x1x1x1:c", "SUM|f32:7x1x1x1:c"], tmp_path, "t", workers=1)
    assert [r.result for r in recs] == [None, {"status": "mtl_unsupported"}]
    assert classify(recs[0]).kind == "no-result"


def test_audit_cli_exit_codes(tmp_path, capsys):
    from airlean.targets.ggml_audit.runner import main
    assert main(["--src", str(tmp_path / "missing")]) == 4                 # no llama.cpp checkout
    assert main(["--list", "--ops", "SUM,NO_SUCH_OP"]) == 2               # a typo must not run nothing
    assert main(["--list", "--families", "rwkvv"]) == 2
    assert "unknown family: rwkvv" in capsys.readouterr().err


def test_an_audit_where_no_case_ran_on_metal_is_not_clean():
    from airlean.targets.ggml_audit.runner import exit_status
    o = lambda kind: _o("SUM|f32:7x1x1x1:c", kind)  # noqa: E731
    assert exit_status([o("ok"), o("mtl-unsupported")], []) == 0
    assert exit_status([o("timeout"), o("mtl-unsupported"), o("no-result")], []) == 3
    assert exit_status([o("ok")], [{"confirmed": True}]) == 1
    assert exit_status([o("ok")], [{"confirmed": False}]) == 0
