"""Wave 5B (T1-9) tests:
- Expanded read/check-only MCP tools (`prove`, `prove_equiv`, `capture_spec`, `check_report`)
- `refcapture.py` multi-output (tuple/dict), `inout`/`old()`, transcendental/activation ops,
  and static `extract_wrapper_requires`
- `mutate_check.py` Rattle-inspired AIR mutation-refutation spec sanity gate
"""

from __future__ import annotations

import json
import os
import struct
from pathlib import Path
from unittest.mock import patch

import pytest

from airlean.checks import mutate_check as mc
from airlean.checks import prove as prove_mod
from airlean.checks.refcapture import (
    CaptureResult,
    capture_reference,
    cross_check_reference,
    extract_wrapper_requires,
)
from airlean.cli import mcp

# ---------------------------------------------------------------------------
# 1. MCP tools: prove, prove_equiv, capture_spec, check_report
# ---------------------------------------------------------------------------


def test_mcp_tools_list_includes_wave5b_readonly_tools() -> None:
    listed = mcp.handle_message({"jsonrpc": "2.0", "id": 100, "method": "tools/list"})
    assert listed is not None
    tools = listed["result"]["tools"]
    names = [t["name"] for t in tools]
    for expected in ("prove", "prove_equiv", "capture_spec", "check_report"):
        assert expected in names
    # Still strictly read/check-only: no shell/exec/record tools and no arbitrary cert output path
    forbidden = {"shell", "exec", "run", "command", "record", "bash", "python"}
    assert forbidden.isdisjoint(names)
    by_name = {t["name"]: t for t in tools}
    assert "cert" not in by_name["prove"]["inputSchema"]["properties"]
    assert "cert" not in by_name["prove_equiv"]["inputSchema"]["properties"]


def test_mcp_tool_prove_inline_and_gpu_replay() -> None:
    hex_a = struct.pack("<2I", 10, 20).hex()
    hex_b = struct.pack("<2I", 3, 4).hex()
    hex_out = struct.pack("<2I", 7, 16).hex()
    fake_res = {
        "status": "refuted",
        "kernel": "add_override",
        "counterexample": {
            "kind": "wrong result",
            "origin": "sat",
            "failed": ["for i in 0..2: out[i] == a[i] + b[i]"],
            "inputs": {
                "a": {"slot": 0, "type": "u32", "hex": hex_a},
                "b": {"slot": 1, "type": "u32", "hex": hex_b},
            },
            "outputs": {
                "out": {"slot": 2, "type": "u32", "hex": hex_out},
            },
        },
    }

    seen_files: list[Path] = []

    def fake_prove(src_path, spec_path, **kwargs):
        seen_files.extend([Path(src_path), Path(spec_path)])
        assert Path(src_path).is_file()
        assert Path(spec_path).is_file()
        spec_txt = Path(spec_path).read_text(encoding="utf-8")
        assert "kernel add_override\n" in spec_txt
        assert kwargs["only"] == ["out[0]"]
        assert kwargs["samples"] == 4
        assert kwargs["timeout"] == 15
        return dict(fake_res)

    with (
        patch.object(prove_mod, "prove", side_effect=fake_prove),
        patch.object(prove_mod, "gpu_replay", return_value="not run: AIRLEAN_NO_GPU is set") as m_gpu,
    ):
        resp = mcp.handle_message({
            "jsonrpc": "2.0",
            "id": 101,
            "method": "tools/call",
            "params": {
                "name": "prove",
                "arguments": {
                    "source": "kernel void add_override(device uint* a [[buffer(0)]]) {}",
                    "spec": "kernel orig\ngrid 2\nthreadgroup 2\nbuffer 0 a u32[2]\n",
                    "kernel": "add_override",
                    "only": ["out[0]"],
                    "samples": 4,
                    "timeout": 15,
                    "gpu": True,
                },
            },
        })

    assert resp is not None
    res = resp["result"]
    assert res["isError"] is False
    sc = res["structuredContent"]
    assert sc["status"] == "refuted"
    assert sc["exit_code"] == 1
    assert sc["gpu"] == "not run: AIRLEAN_NO_GPU is set"
    dec = sc["decoded_counterexample"]
    assert dec["inputs"]["a"]["values"] == [10, 20]
    assert dec["inputs"]["b"]["values"] == [3, 4]
    assert dec["outputs"]["out"]["values"] == [7, 16]
    m_gpu.assert_called_once()
    # Temporary files created for inline source/spec must be cleaned up.
    assert len(seen_files) == 2
    assert all(not p.exists() for p in seen_files)


def test_mcp_tool_prove_equiv_decoded_counterexample(tmp_path: Path) -> None:
    s1 = tmp_path / "k1.metal"
    s2 = tmp_path / "k2.metal"
    sp = tmp_path / "k.spec"
    s1.write_text("kernel void k1() {}", encoding="utf-8")
    s2.write_text("kernel void k2() {}", encoding="utf-8")
    sp.write_text("kernel k1\ngrid 2\nthreadgroup 2\nbuffer 0 a f32[2]\nbuffer 1 out f32[2]\n", encoding="utf-8")

    hex_in = struct.pack("<2f", 1.5, -2.0).hex()
    hex_o1 = struct.pack("<2f", 3.0, -4.0).hex()
    hex_o2 = struct.pack("<2f", 3.0, -3.5).hex()
    fake_res = {
        "status": "refuted",
        "kernel": "k1",
        "kernel2": "k2",
        "counterexample": {
            "kind": "equiv-mismatch",
            "origin": "sat",
            "diff_buffers": ["out"],
            "inputs": {"a": {"slot": 0, "type": "f32", "hex": hex_in}},
            "outputs1": {"out": {"slot": 1, "type": "f32", "hex": hex_o1}},
            "outputs2": {"out": {"slot": 1, "type": "f32", "hex": hex_o2}},
        },
    }

    with patch.object(prove_mod, "prove", return_value=fake_res) as m_prove:
        resp = mcp.handle_message({
            "jsonrpc": "2.0",
            "id": 102,
            "method": "tools/call",
            "params": {
                "name": "prove_equiv",
                "arguments": {
                    "source": str(s1),
                    "source2": str(s2),
                    "spec": str(sp),
                    "kernel2": "k2",
                    "uncompared": ["scratch"],
                    "samples": 8,
                    "timeout": 20,
                },
            },
        })

    assert resp is not None
    res = resp["result"]
    assert res["isError"] is False
    sc = res["structuredContent"]
    assert sc["status"] == "refuted"
    assert sc["exit_code"] == 1
    dec = sc["decoded_counterexample"]
    assert dec["inputs"]["a"]["values"] == pytest.approx([1.5, -2.0])
    assert dec["outputs1"]["out"]["values"] == pytest.approx([3.0, -4.0])
    assert dec["outputs2"]["out"]["values"] == pytest.approx([3.0, -3.5])
    kw = m_prove.call_args.kwargs
    assert kw["equiv"] == s2
    assert kw["kernel2"] == "k2"
    assert kw["uncompared"] == ["scratch"]


def test_mcp_tool_capture_spec_isolated_sandbox(monkeypatch: pytest.MonkeyPatch) -> None:
    monkeypatch.setenv("AWS_SECRET_ACCESS_KEY", "mcp-secret-must-not-leak")
    fn_src = (
        "import os\n"
        "def ref(a, b):\n"
        "    assert 'AWS_SECRET_ACCESS_KEY' not in os.environ\n"
        "    return a + b, a - b\n"
    )
    resp = mcp.handle_message({
        "jsonrpc": "2.0",
        "id": 103,
        "method": "tools/call",
        "params": {
            "name": "capture_spec",
            "arguments": {
                "fn_source": fn_src,
                "inputs": {"a": [0, "u32", 4], "b": [1, "u32", 4]},
                "kernel": "add_sub_u32",
                "grid": 4,
                "threadgroup": 4,
                "samples": 4,
                "extract_requires": True,
            },
        },
    })
    assert resp is not None
    res = resp["result"]
    assert res["isError"] is False
    sc = res["structuredContent"]
    assert sc["schema"] == "airlean-capture-spec"
    assert sc["samples_checked"] == 4
    assert len(sc["outputs"]) == 2
    assert [o["name"] for o in sc["outputs"]] == ["out_0", "out_1"]
    assert [o["slot"] for o in sc["outputs"]] == [2, 3]
    assert "for i in 0..4: out_0[i] == (a[i] + b[i])" in sc["spec_text"]
    assert "for i in 0..4: out_1[i] == (a[i] - b[i])" in sc["spec_text"]
    assert os.environ.get("AWS_SECRET_ACCESS_KEY") == "mcp-secret-must-not-leak"


def test_mcp_tool_check_report_catches_hallucinated_count(tmp_path: Path) -> None:
    findings_doc = {
        "exit_code": 1,
        "coverage": {"launches": 4, "full": 4},
        "findings": [
            {
                "tier": "definite",
                "kind": "oob-read",
                "kernel": "bad_kernel",
                "line": 12,
                "details": {"rule": "out-of-bounds", "trust": {"assumptions": ["A-MEM"]}},
            }
        ],
    }

    # Clean report passes with zero errors
    clean_md = (
        "# AIRLean Summary\n"
        "- 0 CONFIRMED, 1 DEFINITE, 0 SUSPECT\n"
        "- Coverage: 4 of 4 launches\n"
        "- Exit code: 1\n"
        "- DEFINITE: oob-read in `bad_kernel` (assumption A-MEM)\n"
    )
    resp_ok = mcp.handle_message({
        "jsonrpc": "2.0",
        "id": 104,
        "method": "tools/call",
        "params": {
            "name": "check_report",
            "arguments": {"report_markdown": clean_md, "findings_doc": findings_doc},
        },
    })
    assert resp_ok is not None
    sc_ok = resp_ok["result"]["structuredContent"]
    assert resp_ok["result"]["isError"] is False
    assert sc_ok["schema"] == "airlean-check-report"
    assert sc_ok["ok"] is True
    assert sc_ok["error_count"] == 0
    assert sc_ok["errors"] == []

    # Also verify `findings_path` mode works on a JSON file on disk
    fpath = tmp_path / "findings.json"
    fpath.write_text(json.dumps(findings_doc), encoding="utf-8")
    resp_path = mcp.handle_message({
        "jsonrpc": "2.0",
        "id": 106,
        "method": "tools/call",
        "params": {
            "name": "check_report",
            "arguments": {"report_markdown": clean_md, "findings_path": str(fpath)},
        },
    })
    assert resp_path is not None
    assert resp_path["result"]["isError"] is False
    assert resp_path["result"]["structuredContent"]["ok"] is True

    # Hallucinated count (claims 5 DEFINITE instead of 1) + fake assumption ID must be caught
    bad_md = (
        "# AIRLean Summary\n"
        "We found 5 DEFINITE bugs in `ghost_kernel` under assumption A-FAKE-ASSUMPTION.\n"
        "DEFINITE: oob-read in `ghost_kernel`\n"
    )
    resp_bad = mcp.handle_message({
        "jsonrpc": "2.0",
        "id": 105,
        "method": "tools/call",
        "params": {
            "name": "check_report",
            "arguments": {"report_markdown": bad_md, "findings_doc": findings_doc},
        },
    })
    assert resp_bad is not None
    sc_bad = resp_bad["result"]["structuredContent"]
    assert resp_bad["result"]["isError"] is False
    assert sc_bad["ok"] is False
    codes = {e["code"] for e in sc_bad["errors"]}
    assert "tier-count-mismatch" in codes
    assert "unknown-assumption-id" in codes
    assert "ungrounded-finding-claim" in codes


# ---------------------------------------------------------------------------
# 2. refcapture.py upgrades: multi-output, inout/old(), transcendentals, wrapper requires
# ---------------------------------------------------------------------------


def test_refcapture_multi_output_tuple_and_dict() -> None:
    # Tuple output -> consecutive slots out_0, out_1
    res_tuple = capture_reference(
        "def ref(a, b): return a + b, a * b",
        {"a": (0, "u32", 6), "b": (1, "u32", 6)},
        kernel="add_mul_u32",
        grid=6,
        threadgroup=6,
        samples=6,
        seed=2,
    )
    assert isinstance(res_tuple, CaptureResult)
    assert len(res_tuple.outputs) == 2
    assert [(o["name"], o["slot"], o["ty"], o["count"]) for o in res_tuple.outputs] == [
        ("out_0", 2, "u32", 6),
        ("out_1", 3, "u32", 6),
    ]
    assert "buffer 2 out_0 u32[6]" in res_tuple.spec_text
    assert "buffer 3 out_1 u32[6]" in res_tuple.spec_text
    assert "for i in 0..6: out_0[i] == (a[i] + b[i])" in res_tuple.spec_text
    assert "for i in 0..6: out_1[i] == (a[i] * b[i])" in res_tuple.spec_text
    assert res_tuple.samples_checked == 6

    # Dict output -> named keys with consecutive slots
    res_dict = capture_reference(
        "def ref(a, b): return {'sum_out': a + b, 'max_out': maximum(a, b)}",
        {"a": (0, "i32", 4), "b": (1, "i32", 4)},
        kernel="sum_max_i32",
        grid=4,
        threadgroup=4,
        samples=6,
        seed=3,
    )
    assert [(o["name"], o["slot"]) for o in res_dict.outputs] == [("sum_out", 2), ("max_out", 3)]
    assert "buffer 2 sum_out i32[4]" in res_dict.spec_text
    assert "buffer 3 max_out i32[4]" in res_dict.spec_text
    assert "for i in 0..4: sum_out[i] == (a[i] + b[i])" in res_dict.spec_text
    assert "for i in 0..4: max_out[i] == max(a[i], b[i])" in res_dict.spec_text


def test_refcapture_inout_and_inplace_old_references() -> None:
    # 1. Explicit inout=True via 4-tuple input spec
    res_decl = capture_reference(
        "def ref(a, b): return a + b",
        {"a": (0, "u32", 8, True), "b": (1, "u32", 8)},
        kernel="add_inplace_u32",
        grid=8,
        threadgroup=8,
        samples=6,
        seed=1,
    )
    assert res_decl.inout_buffers == ["a"]
    assert res_decl.output_slot == 0
    # Must NOT emit a duplicate buffer declaration for slot 0 or an extra `out` buffer
    assert res_decl.spec_text.count("buffer 0 ") == 1
    assert "buffer 2 " not in res_decl.spec_text
    assert "for i in 0..8: a[i] == (old(a[i]) + b[i])" in res_decl.spec_text

    # 2. Automatic in-place mutation (`a += b`, returning None)
    res_mut = capture_reference(
        "def ref(a, b):\n    a += b\n",
        {"a": (0, "u32", 8), "b": (1, "u32", 8)},
        kernel="iadd_u32",
        grid=8,
        threadgroup=8,
        samples=6,
        seed=2,
    )
    assert res_mut.inout_buffers == ["a"]
    assert "for i in 0..8: a[i] == (old(a[i]) + b[i])" in res_mut.spec_text

    # 3. Partial element in-place mutation (`a[0] = a[0] + 5`)
    res_partial = capture_reference(
        "def ref(a):\n    a[0] = a[0] + 5\n",
        {"a": (0, "u32", 4)},
        kernel="bump0_u32",
        grid=4,
        threadgroup=4,
        samples=6,
        seed=3,
    )
    assert "old(a[0])" in res_partial.spec_text
    assert "old(a[i])" in res_partial.spec_text

    # 4. Cross-check genuinely distinguishes pre-state `old(...)` from post-state `a[i]`
    with pytest.raises(ValueError, match="cross-check failed"):
        cross_check_reference(
            "def ref(a):\n    a += 1\n",
            {"a": (0, "u32", 4)},
            ["for i in 0..4: a[i] == old(a[i])"],
            samples=4,
            seed=1,
        )


@pytest.mark.parametrize(
    "label,fn_src,expected_substr",
    [
        ("exp", "def ref(x): return np.exp(x)", "exp(x[i])"),
        ("exp2", "def ref(x): return np.exp2(x)", "exp2(x[i])"),
        ("relu_np_max", "def ref(x): return np.maximum(x, 0)", "fmax_nan(x[i], 0.0)"),
        ("sigmoid_expr", "def ref(x): return 1 / (1 + np.exp(-x))", "(1.0 / (1.0 + exp((-x[i]))))"),
        ("sigmoid_fn", "def ref(x): return sigmoid(x)", "(1.0 / (1.0 + exp((-x[i]))))"),
        ("rsqrt_expr", "def ref(x): return 1 / np.sqrt(x)", "(1.0 / sqrt(x[i]))"),
        ("rsqrt_fn", "def ref(x): return rsqrt(x)", "(1.0 / sqrt(x[i]))"),
    ],
)
def test_refcapture_transcendental_and_activation_ops(
    label: str,
    fn_src: str,
    expected_substr: str,
) -> None:
    res = capture_reference(
        fn_src,
        {"x": (0, "f32", 6)},
        kernel=f"k_{label}",
        grid=6,
        threadgroup=6,
        samples=6,
        seed=4,
    )
    assert res.samples_checked == 6
    assert expected_substr in res.spec_text, res.spec_text


def test_extract_wrapper_requires_asserts_and_raise_guards() -> None:
    wrapper_src = """
    def launch_add(x, out, n, stride):
        if x is None:
            raise ValueError("x must not be None")
        assert n > 0
        assert 0 < n <= 256
        assert n % 4 == 0 and (stride & 3) == 0
        assert len(x) >= n
        if n > 1024 or stride == 0:
            raise ValueError("invalid launch bounds")
        if not (n % 16 == 0):
            raise ValueError("unaligned")
        return out
    """
    reqs = extract_wrapper_requires(wrapper_src, shapes={"x": (512,)})
    assert "n > 0" in reqs
    assert "0 < n" in reqs
    assert "n <= 256" in reqs
    assert "(n % 4) == 0" in reqs
    assert "(stride & 3) == 0" in reqs
    assert "512 >= n" in reqs
    assert "n <= 1024" in reqs
    assert "stride != 0" in reqs
    assert "(n % 16) == 0" in reqs
    # Non-arithmetic Python guard (`x is None`) must be cleanly ignored.
    assert all("None" not in r for r in reqs)


# ---------------------------------------------------------------------------
# 3. mutate_check.py: Rattle-inspired spec sanity gate
# ---------------------------------------------------------------------------

SAMPLE_ADD_AIR = """\
target triple = "air64_v29-apple-macosx27.2.0"

define void @add_u32(i32 addrspace(1)* %0, i32 addrspace(1)* %1, i32 addrspace(1)* %2, i32 %3) {
  %5 = zext i32 %3 to i64
  %6 = getelementptr inbounds i32, i32 addrspace(1)* %0, i64 %5
  %7 = load i32, i32 addrspace(1)* %6, align 4
  %8 = getelementptr inbounds i32, i32 addrspace(1)* %1, i64 %5
  %9 = load i32, i32 addrspace(1)* %8, align 4
  %10 = add i32 %9, %7
  %11 = getelementptr inbounds i32, i32 addrspace(1)* %2, i64 %5
  store i32 %10, i32 addrspace(1)* %11, align 4
  ret void
}

define void @other_kernel(i32 addrspace(1)* %0, i32 %1) {
  %3 = add i32 %1, 1
  store i32 %3, i32 addrspace(1)* %0, align 4
  ret void
}
"""


def test_mutate_air_text_generates_controlled_scoped_mutants() -> None:
    muts = mc.mutate_air_text(SAMPLE_ADD_AIR, kernel="add_u32")
    names = [name for name, _ in muts]
    assert "flip-add-to-sub" in names
    assert "zero-store-value" in names
    assert "off-by-one-gep" in names

    by_name = dict(muts)
    assert "%10 = sub i32 %9, %7" in by_name["flip-add-to-sub"]
    assert "store i32 0, i32 addrspace(1)* %11" in by_name["zero-store-value"]
    assert "%airlean_mut_gep_0 = add i64 %5, 1" in by_name["off-by-one-gep"]
    # Unrelated kernel `@other_kernel` must remain untouched when scoped to `add_u32`.
    for _, body in muts:
        assert "%3 = add i32 %1, 1" in body
        assert "store i32 %3, i32 addrspace(1)* %0, align 4" in body


def test_mutate_check_catches_tautological_spec_and_passes_tight_spec(tmp_path: Path) -> None:
    ll_file = tmp_path / "add_u32.ll"
    ll_file.write_text(SAMPLE_ADD_AIR, encoding="utf-8")

    tautological_spec = (
        "kernel add_u32\n"
        "grid 4\n"
        "threadgroup 4\n"
        "buffer 0 a u32[4]\n"
        "buffer 1 b u32[4]\n"
        "buffer 2 out u32[4]\n"
        "ensure out[0] == out[0]\n"
    )
    tight_spec = (
        "kernel add_u32\n"
        "grid 4\n"
        "threadgroup 4\n"
        "buffer 0 a u32[4]\n"
        "buffer 1 b u32[4]\n"
        "buffer 2 out u32[4]\n"
        "ensure for i in 0..4: out[i] == a[i] + b[i]\n"
    )

    def _sim_prove(mut_ll: Path, spec_p: Path) -> dict:
        ir = mut_ll.read_text(encoding="utf-8")
        sp = spec_p.read_text(encoding="utf-8")
        # Off-by-one GEP causes OOB fault regardless of spec postcondition
        if "%airlean_mut_gep_" in ir:
            return {"status": "refuted", "counterexample": {"kind": "fault"}}
        # Under a tautological spec, arithmetic/store mutants STILL satisfy `out[0] == out[0]`!
        if "out[0] == out[0]" in sp:
            return {"status": "proved", "kernel": "add_u32"}
        # Under a tight spec (`out[i] == a[i] + b[i]`), every semantic mutant is refuted!
        return {"status": "refuted", "counterexample": {"kind": "wrong result"}}

    rep_weak = mc.mutate_check(ll_file, tautological_spec, prove_fn=_sim_prove)
    assert rep_weak.passed is False
    assert rep_weak.total_mutants >= 3
    survived_names = [m.name for m in rep_weak.survived_mutants]
    assert "flip-add-to-sub" in survived_names
    assert "zero-store-value" in survived_names
    assert rep_weak.to_dict()["survived_count"] == len(rep_weak.survived_mutants)

    rep_tight = mc.mutate_check(ll_file, tight_spec, prove_fn=_sim_prove)
    assert rep_tight.passed is True
    assert rep_tight.survived_mutants == []
    assert len(rep_tight.killed_mutants) == rep_tight.total_mutants
    assert rep_tight.to_dict()["schema"] == "airlean-mutate-check"
    assert rep_tight.to_dict()["passed"] is True
