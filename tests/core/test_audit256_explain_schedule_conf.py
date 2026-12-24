"""Tests for W8-B: explain witness DOT / schedule tokens / loop boundary summary,
diagnostics stall watchdog / UPPAAL feature matrix, SPIN BCS + Stateright symmetry
schedule search, and ESBMC/VerCors/Alive2 conformance generators."""
from __future__ import annotations

import ast
import math
from pathlib import Path

import pytest

from airlean.fuzz.conformance_gen import (
    RELU_BRANCH_MSL,
    RELU_FMAX_MSL,
    SPECIAL_FLOAT_SEEDS,
    build_alive2_gep_inbounds_poison_air,
    build_alive2_select_undef_poison_air,
    build_alive2_shufflevector_undef_poison_air,
    build_alive2_snippets,
    generate_paired_conformance_kernels,
    generate_relu_negzero_pair,
    generate_special_float_cases,
)
from airlean.fuzz.schedule_search import (
    B_PHASE1,
    B_PHASE2,
    RewritePlan,
    bcs_schedules,
    canonical_thread_key,
    collapse_macro_steps,
    dedup_symmetric_states,
    has_global_effect,
    is_thread_local_air_op,
)
from airlean.report.diagnostics import (
    CANONICAL_ENGINES,
    DEFAULT_STALL_THRESHOLD_S,
    NoProgressWatchdog,
    format_feature_matrix,
    stall_breadcrumb,
)
from airlean.report.explain import (
    export_witness_dot,
    format_loop_boundary_summary,
    format_schedule_token,
    parse_schedule_token,
)

# --------------------------------------------------------------------------- 1. explain.py


def test_export_witness_dot_hierarchy_and_colored_edges():
    finding = {
        "kind": "race",
        "kernel": "shared_reduce",
        "line": 42,
        "thread": [[0, 0, 0], [0, 0, 0]],
        "other_thread": [[0, 0, 0], [32, 0, 0]],
        "address": "tg[0]+0x10",
        "details": {"other_line": 45, "other_instruction": "store float %v, ptr addrspace(3) %p"},
    }
    trace = {
        "steps": [
            {"id": "e0", "line": 38, "instruction": "load float, ptr addrspace(3) %p", "tg": [0, 0, 0], "tid": [0, 0, 0]},
            {"id": "e1", "line": 40, "instruction": "call void @air.wg.barrier(i32 2, i32 1)", "tg": [0, 0, 0], "tid": [0, 0, 0]},
        ],
        "partner_steps": [
            {"id": "p0", "line": 40, "instruction": "call void @air.wg.barrier(i32 2, i32 1)"},
        ],
        "fault": {"line": 42, "instruction": "store float %x, ptr addrspace(3) %p", "kind": "race"},
        "edges": [
            {"src": "e0", "dst": "p0", "kind": "rf"},
            {"src": "e1", "dst": "p0", "kind": "sw"},
        ],
    }

    dot = export_witness_dot(finding, trace)
    assert dot.startswith("digraph witness_graph {")
    assert dot.strip().endswith("}")
    # Metal scope hierarchy: threadgroup -> simdgroup -> thread (thread 0 in sg 0, thread 32 in sg 1)
    assert 'label="threadgroup (0,0,0)"' in dot
    assert 'label="simdgroup 0"' in dot
    assert 'label="simdgroup 1"' in dot
    assert 'label="thread (0,0,0)"' in dot
    assert 'label="thread (32,0,0)"' in dot
    # All four relation families present with distinct colors
    assert 'label="po", color="#1f2937"' in dot
    assert 'label="rf", color="#1d4ed8"' in dot
    assert 'label="sw", color="#059669"' in dot
    assert 'label="bar", color="#7c3aed"' in dot
    assert 'color="#dc2626"' in dot and 'dir="both"' in dot


def test_export_witness_dot_explicit_events_and_no_trace():
    # Without trace: still produces valid clustered DOT
    dot_minimal = export_witness_dot({
        "kind": "oob-read",
        "kernel": "shift",
        "line": 12,
        "thread": [[1, 0, 0], [3, 0, 0]],
    })
    assert "digraph witness_graph {" in dot_minimal
    assert 'label="threadgroup (1,0,0)"' in dot_minimal
    assert 'label="simdgroup 0"' in dot_minimal
    assert 'label="thread (3,0,0)"' in dot_minimal
    assert "[oob-read]" in dot_minimal

    # Explicit events + relations
    dot_ev = export_witness_dot(
        {"kind": "barrier-divergence", "kernel": "div_k"},
        {
            "events": [
                {"id": "a0", "tg": 0, "simdgroup": 0, "tid": 0, "line": 10, "op": "write tg[0]"},
                {"id": "a1", "tg": 0, "simdgroup": 0, "tid": 0, "line": 11, "op": "air.wg.barrier"},
                {"id": "b0", "tg": 0, "simdgroup": 1, "tid": 33, "line": 12, "op": "read tg[0]", "fault": True},
            ],
            "edges": [
                ("a0", "b0", "rf"),
                ("a1", "b0", "race"),
            ],
        },
    )
    assert '"a0" -> "a1"' in dot_ev  # auto po within thread 0
    assert '"a0" -> "b0"' in dot_ev
    assert '"a1" -> "b0"' in dot_ev


def test_schedule_token_format_and_parse_roundtrip():
    token = "tg0:t0@12/t1@18/f0@20"
    parsed = parse_schedule_token(token)
    assert parsed == [
        {"tg": 0, "kind": "run", "thread": 0, "at": 12},
        {"tg": 0, "kind": "run", "thread": 1, "at": 18},
        {"tg": 0, "kind": "fire", "simdgroup": 0, "at": 20},
    ]
    assert format_schedule_token(parsed) == token

    # Multi-threadgroup and ReplayPrefix dict input
    rp = {"targetTg": 2, "witnessLine": 99, "choices": [["run", 0], ["run", 1], ["fire", 0]]}
    tok_rp = format_schedule_token(rp)
    assert tok_rp == "tg2:t0/t1/f0"
    assert format_schedule_token(parse_schedule_token(tok_rp)) == tok_rp

    multi = "tg0:t0@4/t1@7;tg1:t2@15*3"
    assert format_schedule_token(parse_schedule_token(multi)) == multi

    assert format_schedule_token([]) == ""
    assert parse_schedule_token("") == []
    assert parse_schedule_token("tg0:") == []

    with pytest.raises(ValueError):
        parse_schedule_token("badtg:t0@1")
    with pytest.raises(ValueError):
        parse_schedule_token("tg0:x9@1")


def test_format_loop_boundary_summary():
    assert format_loop_boundary_summary([]) == "loop boundary summary: (none)"

    # Out-of-order input should be normalized into entry -> head -> back_edge order
    snaps = [
        {
            "loop": "L0",
            "iteration": 1,
            "boundary": "back_edge",
            "line": 28,
            "vars": {"i": 1, "acc": 3.5},
            "access_flags": {"shared": {"read": True, "write": True}},
        },
        {
            "loop": "L0",
            "iteration": 1,
            "boundary": "entry",
            "line": 14,
            "vars": {"i": 0, "acc": 0.0},
            "access_flags": {"shared": {"read": False, "write": False}},
        },
        {
            "loop": "L0",
            "iteration": 1,
            "boundary": "head",
            "line": 18,
            "vars": {"i": 0, "acc": 0.0},
            "access_flags": {"shared": {"read": True, "write": False}},
            "invariants": ["0 <= i < N"],
        },
    ]
    rendered = format_loop_boundary_summary(snaps)
    pos_entry = rendered.index("[entry")
    pos_head = rendered.index("[head")
    pos_back = rendered.index("[back_edge]")
    assert pos_entry < pos_head < pos_back
    assert "i=1 (was 0)" in rendered
    assert "acc=3.5 (was 0)" in rendered
    assert "shared=RW" in rendered
    assert "shared=R" in rendered
    assert "0 <= i < N" in rendered


# --------------------------------------------------------------------------- 2. diagnostics.py


def test_stall_breadcrumb_and_watchdog_10s():
    now = [100.0]
    emitted: list[dict] = []
    wd = NoProgressWatchdog(
        "stageB",
        clock=lambda: now[0],
        on_stall=emitted.append,
    )
    assert wd.stall_threshold_s == DEFAULT_STALL_THRESHOLD_S == 10.0

    with wd.scope("dispatch:seq=7"):
        with wd.scope("tg=(0,0,0)"):
            # Before 10s: no stall emitted
            now[0] = 109.9
            assert wd.check() is None
            assert emitted == []

            # At 10.0s: stall breadcrumb emitted with non-tiered metadata
            now[0] = 110.0
            crumb = wd.check(extra={"pc": 42})
            assert crumb is not None
            assert crumb["kind"] == "no-progress-stall"
            assert crumb["tiered"] is False
            assert "tier" not in crumb
            assert crumb["stage"] == "stageB"
            assert crumb["elapsed_s"] == 10.0
            assert crumb["scope_frames"] == ["dispatch:seq=7", "tg=(0,0,0)"]
            assert crumb["breadcrumb"] == "dispatch:seq=7 > tg=(0,0,0)"
            assert crumb["details"]["pc"] == 42
            assert len(emitted) == 1

            # Suppressed within repeat_interval_s
            now[0] = 115.0
            assert wd.check() is None

            # Emits again once repeat_interval_s passes
            now[0] = 120.5
            crumb2 = wd.check()
            assert crumb2 is not None and crumb2["elapsed_s"] == 20.5

            # Heartbeat resets stall timer
            wd.heartbeat()
            now[0] = 125.0
            assert wd.check() is None

    diags = wd.to_diagnostics()
    assert len(diags) == 2
    assert all(d.channel == "no-progress-stall" and d.to_dict()["tiered"] is False for d in diags)

    direct = stall_breadcrumb("prove", 12.3456, ["kernel:foo", "loop:L1"])
    assert direct["kind"] == "no-progress-stall"
    assert direct["tiered"] is False
    assert direct["elapsed_s"] == 12.346


def test_format_feature_matrix_all_engines():
    support = {
        "kernel": "fused_attn",
        "stageB": {"applicable": True, "disqualifiers": []},
        "stageC": {"applicable": False, "disqualifiers": ["indirect_call", "float_atomics"]},
        "prove": {"status": "disqualified", "reasons": ["unbounded_loop"]},
        "overflow": True,
        "nan": {"applicable": True, "disqualifiers": ["fast_math_approx"]},
    }
    text = format_feature_matrix(support)
    assert "fused_attn" in text
    for eng in CANONICAL_ENGINES:
        assert eng in text
    assert "indirect_call, float_atomics" in text
    assert "unbounded_loop" in text
    assert "partial" in text  # nan has applicable=True with a caveat disqualifier
    assert "3/5 applicable" in text
    assert "disqualified: stageC, prove" in text


# --------------------------------------------------------------------------- 3. schedule_search.py


def test_is_thread_local_air_op_and_macro_step_collapsing():
    # Pure local instructions
    assert is_thread_local_air_op("%1 = add i32 %a, %b") is True
    assert is_thread_local_air_op("%2 = fmul float %x, %y") is True
    assert is_thread_local_air_op("%3 = getelementptr inbounds float, ptr addrspace(1) %base, i64 %idx") is True
    assert is_thread_local_air_op("%4 = alloca i32, align 4") is True
    assert is_thread_local_air_op("%5 = load i32, ptr addrspace(5) %slot, align 4") is True
    assert is_thread_local_air_op("%6 = call float @air.fma.f32(float %a, float %b, float %c)") is True

    # Global / shared / sync instructions
    assert is_thread_local_air_op("%7 = load float, ptr addrspace(1) %p, align 4") is False
    assert is_thread_local_air_op("store float %v, ptr addrspace(3) %tg, align 4") is False
    assert is_thread_local_air_op("%8 = atomicrmw add ptr addrspace(1) %p, i32 1 monotonic") is False
    assert is_thread_local_air_op("fence seq_cst") is False
    assert is_thread_local_air_op("call void @air.wg.barrier(i32 2, i32 1)") is False
    assert is_thread_local_air_op("%9 = call float @air.simd_shuffle_xor.f32(float %x, i16 1)") is False
    assert is_thread_local_air_op("call void @unknown_ext_fn(ptr addrspace(1) %p)") is False
    assert has_global_effect("store float %v, ptr addrspace(3) %tg, align 4") is True

    prog = [
        "%1 = add i32 %tid, 1",
        "%2 = mul i32 %1, 4",
        "%3 = getelementptr inbounds float, ptr addrspace(3) %tg, i32 %2",
        "store float 1.0, ptr addrspace(3) %3, align 4",  # global #1
        "%4 = add i32 %tid, 2",
        "%5 = load float, ptr addrspace(3) %3, align 4",   # global #2
        "ret void",                                        # trailing local block
    ]
    macros = collapse_macro_steps(0, prog)
    assert len(macros) == 3
    assert macros[0].has_global is True and len(macros[0].instructions) == 4
    assert macros[1].has_global is True and len(macros[1].instructions) == 2
    assert macros[2].has_global is False and macros[2].instructions == ("ret void",)


def test_bcs_schedules_two_phase_preemption_bounds():
    # With max_preemptions=0, threads run to completion without mid-run preemption
    sched0 = bcs_schedules([2, 2], max_preemptions=0, target_tg=1, witness_line=42, include_phases=True)
    assert len(sched0) == 2
    choices0 = [s["choices"] for s in sched0]
    assert [["run", 0], ["run", 0], ["run", 1], ["run", 1]] in choices0
    assert [["run", 1], ["run", 1], ["run", 0], ["run", 0]] in choices0
    assert all(s["preemptions"] == 0 for s in sched0)
    assert all(B_PHASE2 not in s["phases"] for s in sched0)
    assert all(set(s["phases"]) == {B_PHASE1} for s in sched0)
    # Matches Lean ReplayPrefix JSON keys
    assert all(s["targetTg"] == 1 and s["witnessLine"] == 42 for s in sched0)
    # Zero-FP invariant: never emits a bug tier
    assert all("tier" not in s for s in sched0)

    # With max_preemptions=1, allows exactly one preemption (e.g. t0 -> t1, t1 -> t0)
    sched1 = bcs_schedules([2, 2], max_preemptions=1, include_phases=True)
    choices1 = [s["choices"] for s in sched1]
    assert [["run", 0], ["run", 1], ["run", 1], ["run", 0]] in choices1
    assert [["run", 0], ["run", 1], ["run", 0], ["run", 1]] not in choices1  # needs 2 preemptions
    assert all(s["preemptions"] <= 1 for s in sched1)
    assert any(B_PHASE2 in s["phases"] for s in sched1)

    # With max_preemptions=2, full alternation is reached
    sched2 = bcs_schedules([2, 2], max_preemptions=2)
    choices2 = [s["choices"] for s in sched2]
    assert [["run", 0], ["run", 1], ["run", 0], ["run", 1]] in choices2

    # AIR instruction stream input collapses local ops into macro-steps
    air_t0 = ["%a = add i32 1, 2", "%b = mul i32 %a, 3", "store i32 %b, ptr addrspace(3) %p"]
    air_t1 = ["%c = add i32 4, 5", "store i32 %c, ptr addrspace(3) %p"]
    collapsed = bcs_schedules([air_t0, air_t1], max_preemptions=0, collapse_local=True)
    assert all(len(s["choices"]) == 2 for s in collapsed)


def test_rewrite_plan_symmetry_canonicalization_preserves_original_replay_prefix():
    plan = RewritePlan.from_choices([["run", 3], ["run", 1], ["run", 3], ["fire", 0]])
    assert plan.mapping == {3: 0, 1: 1}
    assert plan.inverse == {0: 3, 1: 1}
    assert plan.rewrite_choices([["run", 3], ["run", 1], ["fire", 0]]) == (("run", 0), ("run", 1), ("fire", 0))

    # Symmetric states with swapped thread IDs and owner references collapse to the same canonical key
    st_a = {"shared": {"x": 7, "last_writer": 0}, "threads": {0: {"pc": 2}, 1: {"pc": 0}}}
    st_b = {"shared": {"x": 7, "last_writer": 1}, "threads": {0: {"pc": 0}, 1: {"pc": 2}}}
    st_c = {"shared": {"x": 7, "last_writer": 0}, "threads": {0: {"pc": 0}, 1: {"pc": 2}}}
    assert canonical_thread_key(st_a) == canonical_thread_key(st_b)
    assert canonical_thread_key(st_a) != canonical_thread_key(st_c)

    # Dedup keeps the FIRST item with its ORIGINAL un-canonicalized ReplayPrefix intact!
    rp_first = {"targetTg": 0, "witnessLine": 25, "choices": [["run", 1], ["run", 1], ["run", 0]]}
    rp_sym = {"targetTg": 0, "witnessLine": 25, "choices": [["run", 0], ["run", 0], ["run", 1]]}
    rp_diff = {"targetTg": 0, "witnessLine": 25, "choices": [["run", 0], ["run", 1], ["run", 0]]}
    deduped_pairs = dedup_symmetric_states([(st_b, rp_first), (st_a, rp_sym), (st_c, rp_diff)])
    assert len(deduped_pairs) == 2
    assert deduped_pairs[0][1] == rp_first  # concrete thread IDs [1, 1, 0] NOT rewritten!
    assert deduped_pairs[1][1] == rp_diff

    # Also deduplicates raw BCS ReplayPrefix schedules directly while preserving exact choices
    bcs = bcs_schedules([2, 2], max_preemptions=1)
    deduped_scheds = dedup_symmetric_states(bcs)
    assert len(deduped_scheds) < len(bcs)
    assert deduped_scheds[0] in bcs


# --------------------------------------------------------------------------- 4. conformance_gen.py


def test_special_float_seeds_and_paired_conformance_kernels():
    assert len(SPECIAL_FLOAT_SEEDS) == 5
    neg_z, pos_z, nan_v, pos_inf, neg_inf = SPECIAL_FLOAT_SEEDS
    assert neg_z == 0.0 and math.copysign(1.0, neg_z) == -1.0
    assert pos_z == 0.0 and math.copysign(1.0, pos_z) == 1.0
    assert math.isnan(nan_v)
    assert math.isinf(pos_inf) and pos_inf > 0
    assert math.isinf(neg_inf) and neg_inf < 0

    folded, unfolded = generate_paired_conformance_kernels("add", "float", -0.0, +0.0)
    assert "#include <metal_stdlib>" in folded and "#include <metal_stdlib>" in unfolded
    assert "const float a = (-0.0f);" in folded
    assert "const float b = (0.0f);" in folded
    assert "device const float* in_a [[buffer(0)]]" in unfolded
    assert "device const float* in_b [[buffer(1)]]" in unfolded
    assert "device float* out [[buffer(2)]]" in unfolded
    assert "((a) + (b))" in folded and "((a) + (b))" in unfolded

    # Half/int/unary ops
    f_h, u_h = generate_paired_conformance_kernels("fmax", "half", float("nan"), -0.0)
    assert "static_cast<half>(NAN)" in f_h
    assert "fmax(a, b)" in u_h

    f_u, u_u = generate_paired_conformance_kernels("sqrt", "float", float("inf"))
    assert "const float a = INFINITY;" in f_u
    assert "in_b" not in u_u

    # ReLU -0.0f paired templates
    relu_b, relu_f = generate_relu_negzero_pair("float")
    assert relu_b == RELU_BRANCH_MSL and relu_f == RELU_FMAX_MSL
    assert "(y < 0.0f) ? 0.0f : y" in relu_b
    assert "fmax(y, 0.0f)" in relu_f

    relu_bh, relu_fh = generate_relu_negzero_pair("half")
    assert "half y = inp[gid];" in relu_bh and "fmax(y, static_cast<half>((0.0f)))" in relu_fh

    cases = generate_special_float_cases("mul", "float")
    assert len(cases) == len(SPECIAL_FLOAT_SEEDS) ** 2
    unary_cases = generate_special_float_cases("relu_fmax", "float")
    assert len(unary_cases) == len(SPECIAL_FLOAT_SEEDS)


def test_alive2_undef_poison_air_builders():
    snips = build_alive2_snippets()
    assert set(snips) == {"select", "shufflevector", "gep_inbounds"}

    sel_arm = build_alive2_select_undef_poison_air(mode="poison_arm")
    assert "select i1 %cond, i32 %x, i32 poison" in sel_arm
    sel_uc = build_alive2_select_undef_poison_air(mode="undef_cond")
    assert "select i1 undef, i32 %x, i32 %y" in sel_uc

    shuf = build_alive2_shufflevector_undef_poison_air(elem_ty="float", lanes=4)
    assert "shufflevector <4 x float> %a, <4 x float> %b" in shuf
    assert "i32 poison" in shuf and "i32 undef" in shuf

    gep = build_alive2_gep_inbounds_poison_air(elem_ty="float", addrspace=1, index="poison", use_freeze=True)
    assert "getelementptr inbounds float, ptr addrspace(1) %base, i64 poison" in gep
    assert "freeze ptr addrspace(1) %p" in gep


# --------------------------------------------------------------------------- 5. Architecture boundary guard


def test_shipped_report_modules_do_not_import_fuzz():
    root = Path(__file__).resolve().parents[2]
    for rel in ("airlean/report/explain.py", "airlean/report/diagnostics.py"):
        tree = ast.parse((root / rel).read_text(encoding="utf-8"), filename=rel)
        for node in ast.walk(tree):
            if isinstance(node, ast.Import):
                for alias in node.names:
                    assert not alias.name.startswith("airlean.fuzz"), f"{rel} imports {alias.name}"
            elif isinstance(node, ast.ImportFrom):
                mod = node.module or ""
                assert not mod.startswith("airlean.fuzz"), f"{rel} imports from {mod}"
