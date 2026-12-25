"""Verification suite for LeanCore-4 pure-Lean hazard trace extractor, Clang ABI parser,
auto-harness synthesizer, and `Cmd.HazardExtCmd` JSON-RPC dispatcher."""

from __future__ import annotations

import base64
import json
import os
import re
import struct
import subprocess
import sys
from pathlib import Path

import pytest

REPO = Path(__file__).resolve().parents[2]
LEAN_DIR = REPO / "lean"

NEW_LEAN_FILES = [
    LEAN_DIR / "AIRLean" / "Hazard" / "TraceExtract.lean",
    LEAN_DIR / "AIRLean" / "Verdict" / "ClangAbiParse.lean",
    LEAN_DIR / "AIRLean" / "Verdict" / "AutoHarness.lean",
    LEAN_DIR / "Cmd" / "HazardExtCmd.lean",
]

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

HEADLINE_THEOREMS = [
    "AIRLean.Hazard.TraceExtract.extractRemanence_empty_clean",
    "AIRLean.Hazard.TraceExtract.extractFrameRing_single_frame_no_reuse",
    "AIRLean.Hazard.TraceExtract.classifyGpuError_timeout_never_definite",
    "AIRLean.Hazard.TraceExtract.checkLaunchLimits_exceed_detected",
    "AIRLean.Verdict.ClangAbiParse.mslVecSpec_float3_align16",
    "AIRLean.Verdict.ClangAbiParse.mslVecSpec_packedFloat3_size12",
    "AIRLean.Verdict.ClangAbiParse.parseClangLayout_deterministic",
    "AIRLean.Verdict.ClangAbiParse.checkClangVsAirAbi_sound",
    "AIRLean.Verdict.AutoHarness.autoHarness_tg_within_max",
    "AIRLean.Verdict.AutoHarness.autoHarness_grid_positive",
    "AIRLean.Verdict.AutoHarness.fcMatrix_bounded_size",
]

EXPECTED_OPS = [
    "ping",
    "extract_remanence",
    "extract_remanence_file",
    "extract_frame_ring",
    "extract_frame_ring_file",
    "classify_gpu_errors",
    "check_launch_limits",
    "hazard_assumptions",
    "parse_clang_abi",
    "check_clang_vs_air_abi",
    "auto_harness",
    "fc_matrix",
]


def _lean_env() -> dict[str, str]:
    env = dict(os.environ)
    extra = f"{Path.home() / '.elan' / 'bin'}:/opt/homebrew/bin:/usr/local/bin"
    env["PATH"] = f"{extra}:{env.get('PATH', '')}"
    return env


def _run_lean_stdin(snippet: str) -> str:
    proc = subprocess.run(
        ["lake", "env", "lean", "--stdin"],
        input=snippet,
        cwd=LEAN_DIR,
        env=_lean_env(),
        capture_output=True,
        text=True,
        timeout=120,
    )
    assert proc.returncode == 0, f"lean --stdin failed:\nSTDOUT:\n{proc.stdout}\nSTDERR:\n{proc.stderr}"
    return proc.stdout


def test_new_lean_files_exist_zero_partial_and_clean_forbidden() -> None:
    partial_re = re.compile(r"^\s*(?:private\s+|protected\s+)?partial\s+def\b", re.M)
    sys.path.insert(0, str(REPO / "scripts"))
    try:
        import lean_forbidden  # type: ignore[import-not-found]
        for path in NEW_LEAN_FILES:
            assert path.is_file(), f"missing {path}"
            text = path.read_text(encoding="utf-8")
            assert partial_re.search(text) is None, f"forbidden `partial def` in {path}"
            bad = lean_forbidden._scan_text(lean_forbidden.strip(text), path.relative_to(LEAN_DIR))
            assert not bad, f"forbidden constructs in {path}: {bad}"
    finally:
        sys.path.pop(0)


@pytest.mark.parametrize(
    "rel_path",
    [
        "AIRLean/Hazard/TraceExtract.lean",
        "AIRLean/Verdict/ClangAbiParse.lean",
        "AIRLean/Verdict/AutoHarness.lean",
        "Cmd/HazardExtCmd.lean",
    ],
)
def test_lean_files_compile_cleanly(rel_path: str) -> None:
    olean = LEAN_DIR / ".lake" / "build" / "lib" / "lean" / Path(rel_path).with_suffix(".olean")
    if olean.is_file():
        return
    proc = subprocess.run(
        ["lake", "env", "lean", rel_path],
        cwd=LEAN_DIR,
        env=_lean_env(),
        capture_output=True,
        text=True,
        timeout=120,
    )
    assert proc.returncode == 0, f"lake env lean {rel_path} failed:\n{proc.stdout}\n{proc.stderr}"


def test_headline_theorems_axiom_audit() -> None:
    lines = [
        "import AIRLean.Hazard.TraceExtract",
        "import AIRLean.Verdict.ClangAbiParse",
        "import AIRLean.Verdict.AutoHarness",
        *[f"#print axioms {thm}" for thm in HEADLINE_THEOREMS],
    ]
    out = _run_lean_stdin("\n".join(lines) + "\n")
    for thm in HEADLINE_THEOREMS:
        m = re.search(rf"'{re.escape(thm)}' depends on axioms: \[([^\]]*)\]", out)
        no_ax = f"'{thm}' does not depend on any axioms" in out
        assert m or no_ax, f"missing axiom output for {thm}:\n{out}"
        if m:
            used = {tok.strip() for tok in m.group(1).split(",") if tok.strip()}
            disallowed = used - ALLOWED_AXIOMS
            assert not disallowed, f"{thm} uses disallowed axioms {disallowed}"


def test_eval_trace_extract_and_hazard_ext_rpc(tmp_path: Path) -> None:
    rem_jsonl = "\n".join(
        [
            json.dumps({"ev": "buffer", "n": 1, "uid": 10, "len": 64, "uninit": True}),
            json.dumps({"ev": "buffer", "n": 2, "uid": 20, "len": 64}),
            json.dumps(
                {
                    "ev": "blit",
                    "n": 3,
                    "cb": 1,
                    "enc": 1,
                    "op": "copy",
                    "src": ["b10", 10],
                    "dst": ["b20", 20],
                    "src_off": 0,
                    "dst_off": 0,
                    "size": 32,
                }
            ),
            json.dumps(
                {
                    "ev": "indirect_read",
                    "n": 4,
                    "cb": 1,
                    "enc": 2,
                    "op": "indirect_args",
                    "src": ["b20", 20],
                    "src_off": 0,
                    "size": 12,
                }
            ),
            json.dumps(
                {
                    "ev": "dispatch",
                    "n": 5,
                    "cb": 1,
                    "enc": 2,
                    "seq": 1,
                    "kernel": "consumer_k",
                    "bufs": [["b20", 20]],
                }
            ),
            json.dumps(
                {
                    "ev": "blit",
                    "n": 6,
                    "cb": 1,
                    "enc": 3,
                    "op": "fill",
                    "dst": ["b20", 20],
                    "dst_off": 0,
                    "size": 64,
                }
            ),
            json.dumps(
                {
                    "ev": "dispatch",
                    "n": 7,
                    "cb": 1,
                    "enc": 4,
                    "seq": 2,
                    "kernel": "clean_k",
                    "bufs": [["b20", 20]],
                }
            ),
        ]
    )
    rem_file = tmp_path / "rem.events.jsonl"
    rem_file.write_text(rem_jsonl + "\n", encoding="utf-8")

    ring_jsonl = "\n".join(
        [
            json.dumps({"ev": "cb", "n": 1, "cb": 100, "q": 1}),
            json.dumps({"ev": "commit", "n": 2, "cb": 100, "q": 1}),
            json.dumps({"ev": "cb", "n": 3, "cb": 101, "q": 1}),
            json.dumps({"ev": "commit", "n": 4, "cb": 101, "q": 1}),
            json.dumps({"ev": "complete", "n": 10, "cb": 100, "status": 4}),
            json.dumps({"ev": "cb", "n": 11, "cb": 102, "q": 1}),
            json.dumps({"ev": "commit", "n": 12, "cb": 102, "q": 1}),
            json.dumps(
                {
                    "ev": "complete",
                    "n": 20,
                    "cb": 101,
                    "status": 5,
                    "code": 3,
                    "domain": "MTLCommandBufferErrorDomain",
                    "error": "page fault",
                    "encoder_info": [{"state": 2, "label": "airlean:enc:5", "signposts": ["airlean:seq:7"]}],
                }
            ),
            json.dumps(
                {
                    "ev": "dispatch",
                    "n": 15,
                    "cb": 101,
                    "enc": 5,
                    "seq": 7,
                    "kernel": "fault_k",
                    "bufs": [["b1", 50]],
                }
            ),
            json.dumps(
                {
                    "ev": "dispatch",
                    "n": 25,
                    "cb": 102,
                    "enc": 6,
                    "seq": 8,
                    "kernel": "later_k",
                    "bufs": [["b1", 50]],
                }
            ),
            json.dumps({"ev": "mtl4", "n": 30}),
            json.dumps({"ev": "guard_efault", "n": 31}),
        ]
    )
    ring_file = tmp_path / "ring.events.jsonl"
    ring_file.write_text(ring_jsonl + "\n", encoding="utf-8")

    requests = [
        {"op": "ping"},
        {
            "op": "extract_remanence_file",
            "path": str(rem_file),
            "read_by_op": {"5": {"20": [[0, 16]]}, "7": {"20": [[0, 16]]}},
            "kernel_by_op": {"5": "consumer_k", "7": "clean_k"},
        },
        {
            "op": "extract_frame_ring_file",
            "path": str(ring_file),
            "slots": [
                {
                    "frame_idx": 0,
                    "ring_size": 3,
                    "cb_id": 100,
                    "buf_uid": 50,
                    "present_epoch": 0,
                    "gpu_read_ivs": [[0, 16]],
                    "cpu_write_ivs": [],
                    "is_cpu_write": False,
                },
                {
                    "frame_idx": 3,
                    "ring_size": 3,
                    "cb_id": 101,
                    "buf_uid": 50,
                    "present_epoch": 3,
                    "gpu_read_ivs": [],
                    "cpu_write_ivs": [[0, 16]],
                    "is_cpu_write": True,
                },
                {
                    "frame_idx": 6,
                    "ring_size": 3,
                    "cb_id": 102,
                    "buf_uid": 50,
                    "present_epoch": 6,
                    "gpu_read_ivs": [],
                    "cpu_write_ivs": [[0, 16]],
                    "is_cpu_write": True,
                },
            ],
            "diffs_by_key": [
                {
                    "cb_id": 101,
                    "buf_uid": 50,
                    "diffs": [{"byte_off": 4, "cpu_pre_val": 1, "cpu_post_val": 2, "exact_gpu_read": True}],
                }
            ],
        },
        {"op": "classify_gpu_errors", "cb": 7, "code": 2, "domain": "MTLCommandBufferErrorDomain", "later_ops": 3},
        {"op": "classify_gpu_errors", "path": str(ring_file)},
        {
            "op": "check_launch_limits",
            "kernel": "big_k",
            "tpt": [32, 32, 2],
            "max_threads": 1024,
            "grid": [4294967296, 1, 1],
            "dispatch_kind": "threads",
            "static_tg": 16384,
            "dynamic_tg": 32768,
            "tg_limit": 65536,
        },
        {"op": "hazard_assumptions", "path": str(ring_file)},
    ]

    lean_prog = ["import Cmd.HazardExtCmd", "open Lean AIRLean.Cmd.HazardExtCmd", "#eval show IO Unit from do"]
    for req in requests:
        escaped = json.dumps(req).replace("\\", "\\\\").replace('"', '\\"')
        lean_prog.append(
            f'  match Json.parse "{escaped}" with'
            f'  | .ok j => IO.println (← handleRequest j).compress'
            f'  | .error e => throw (IO.userError e)'
        )
    out = _run_lean_stdin("\n".join(lean_prog) + "\n")
    res = [json.loads(line) for line in out.splitlines() if line.strip().startswith("{")]
    assert len(res) == len(requests), f"unexpected response count: {out}"

    # 1. ping
    assert res[0]["ok"] is True
    assert res[0]["ops"] == EXPECTED_OPS

    # 2. extract_remanence_file: op 4 indirect_args (definite) + op 5 dispatch (definite); op 7 cleaned by fill!
    rem = res[1]
    assert rem["ok"] is True
    assert rem["count"] == 2
    assert rem["obligations"][0]["kind"] == "indirect-unwritten-read"
    assert rem["obligations"][0]["tier"] == "definite"
    assert rem["obligations"][0]["indirect_size"] == 12
    assert rem["obligations"][1]["kind"] == "remanence-chain"
    assert rem["obligations"][1]["tier"] == "definite"
    assert rem["obligations"][1]["consumer_op_n"] == 5

    # 3. extract_frame_ring_file: cb 100 -> 101 unordered with diff => definite; cb 100 -> 102 ordered (complete 10 < commit 12) => skipped!
    fr = res[2]
    assert fr["ok"] is True
    assert fr["count"] == 1
    assert fr["obligations"][0]["tier"] == "definite"
    assert fr["obligations"][0]["old_use"]["cb_id"] == 100
    assert fr["obligations"][0]["new_use"]["cb_id"] == 101

    # 4. classify_gpu_errors (timeout): never definite or confirmed
    g_to = res[3]
    assert g_to["ok"] is True
    assert g_to["tier"] == "suspect"
    assert g_to["error_class"] == "timeout"
    assert g_to["program_caused"] is False

    # 5. classify_gpu_errors (trace): page fault + later op on uid 50 => confirmed + attributed dispatch seq 7
    g_tr = res[4]
    assert g_tr["ok"] is True
    assert g_tr["count"] == 1
    assert g_tr["errors"][0]["tier"] == "confirmed"
    assert g_tr["errors"][0]["error_class"] == "page fault"
    assert g_tr["errors"][0]["later_ops"] == 1
    assert g_tr["errors"][0]["attributed_dispatches"][0]["seq"] == 7

    # 6. check_launch_limits: detects launch-threads (definite), launch-tg-memory (suspect @ 48KiB), grid-axis-wrap (definite)
    ln = res[5]
    assert ln["ok"] is False
    rules = {v["rule"]: v["tier"] for v in ln["violations"]}
    assert rules == {
        "launch-threads": "definite",
        "launch-tg-memory": "suspect",
        "grid-axis-wrap": "definite",
    }

    # 7. hazard_assumptions
    ha = res[6]
    assert ha["ok"] is True
    assert ha["summary"]["has_mtl4"] is True
    assert ha["summary"]["has_guard_efault"] is True
    assert ha["summary"]["has_gpu_errors"] is True
    assert ha["constants"]["MAX_THREADS_PER_THREADGROUP"] == 1024
    assert ha["constants"]["TG_MEMORY_WORKS"] == 65536


def test_eval_clang_abi_parse_and_auto_harness_rpc() -> None:
    single_line_dump = "Layout(struct Params, size=128, align=32, fieldOffsets=[0, 96])"
    multiline_clang_dump = (
        "*** Dumping AST Record Layout\n"
        "Type: struct Params\n"
        "Layout: <ASTRecordLayout\n"
        "  Size:128\n"
        "  DataSize:128\n"
        "  Alignment:32\n"
        "  FieldOffsets: [0, 96]>\n"
    )
    requests = [
        {"op": "parse_clang_abi", "dump_text": single_line_dump},
        {"op": "parse_clang_abi", "dump_text": multiline_clang_dump},
        {
            "op": "check_clang_vs_air_abi",
            "dump_text": single_line_dump,
            "struct_name": "Params",
            "msl_fields": [{"name": "pos", "type": "float3"}, {"name": "flags", "type": "uint"}],
        },
        {
            "op": "check_clang_vs_air_abi",
            "dump_text": single_line_dump,
            "struct_name": "Params",
            "msl_fields": [{"name": "pos", "type": "packed_float3"}, {"name": "flags", "type": "uint"}],
        },
        {
            "op": "auto_harness",
            "file": "demo.metal",
            "kernel": "vec_add",
            "grid": [0, 0, 0],
            "threadgroup": [128, 2, 1],
            "kernel_info": {
                "max_work_group_size": 64,
                "args": [
                    {
                        "index": 0,
                        "kind": "buffer",
                        "name": "inp",
                        "type_name": "const device float3*",
                        "address_space": 1,
                        "location_index": 0,
                        "access": "read",
                        "unused": False,
                        "elem": "float",
                    },
                    {
                        "index": 1,
                        "kind": "buffer",
                        "name": "out",
                        "type_name": "device float*",
                        "address_space": 1,
                        "location_index": 1,
                        "access": "write",
                        "unused": False,
                        "elem": "float",
                    },
                    {
                        "index": 2,
                        "kind": "buffer",
                        "name": "params",
                        "type_name": "constant uint*",
                        "address_space": 2,
                        "location_index": 2,
                        "access": "read",
                        "unused": False,
                        "elem": "uint",
                    },
                    {
                        "index": 3,
                        "kind": "threadgroup",
                        "name": "scratch",
                        "type_name": "threadgroup float*",
                        "location_index": 0,
                        "unused": False,
                        "elem": "float",
                    },
                    {
                        "index": 4,
                        "kind": "texture",
                        "name": "tex",
                        "location_index": 0,
                        "unused": False,
                    },
                ],
                "function_constants": [
                    {"index": 0, "type": "bool", "name": "kUseBias"},
                    {"index": 1, "type": "int", "name": "kTile"},
                ],
            },
        },
        {
            "op": "fc_matrix",
            "max_combinations": 4,
            "function_constants": [
                {"index": 0, "type": "bool"},
                {"index": 1, "type": "int"},
            ],
        },
    ]

    lean_prog = ["import Cmd.HazardExtCmd", "open Lean AIRLean.Cmd.HazardExtCmd", "#eval show IO Unit from do"]
    for req in requests:
        escaped = json.dumps(req).replace("\\", "\\\\").replace('"', '\\"')
        lean_prog.append(
            f'  match Json.parse "{escaped}" with'
            f'  | .ok j => IO.println (← handleRequest j).compress'
            f'  | .error e => throw (IO.userError e)'
        )
    out = _run_lean_stdin("\n".join(lean_prog) + "\n")
    res = [json.loads(line) for line in out.splitlines() if line.strip().startswith("{")]
    assert len(res) == len(requests), f"unexpected response count: {out}"

    # 1 & 2. Both Layout(...) and multiline <ASTRecordLayout> produce identical Params layout
    p1 = res[0]["structs"]["Params"]
    p2 = res[1]["structs"]["Params"]
    assert p1 == p2
    assert p1["size"] == 16 and p1["align"] == 4
    assert [f["offset"] for f in p1["fields"]] == [0, 12]

    # 3. C float[3]+uint vs MSL float3+uint -> field-offset-drift + stride-skew (definite)
    bad = res[2]
    assert bad["ok"] is False
    assert bad["tier"] == "definite"
    kinds = {m["kind"] for m in bad["mismatches"]}
    assert "field-offset-drift" in kinds
    assert "stride-skew" in kinds

    # 4. C float[3]+uint vs MSL packed_float3+uint -> clean (0 mismatches)
    good = res[3]
    assert good["ok"] is True
    assert good["tier"] == "none"
    assert good["mismatches"] == []

    # 5. auto_harness clamps grid >= 1 and threadgroup product <= max_work_group_size (64)
    spec = res[4]["spec"]
    assert spec["grid"] == [1, 1, 1]
    tg = spec["threadgroup"]
    assert all(d >= 1 for d in tg)
    assert tg[0] * tg[1] * tg[2] <= 64
    assert [b["name"] for b in spec["buffers"]] == ["inp", "out", "params"]
    assert spec["buffers"][0]["dtype"] == "float32"
    assert spec["buffers"][0]["shape"] == [256 * 4]  # float3 lane stride 4
    assert spec["buffers"][1]["fill"] == "0"  # write-only buffer
    assert spec["buffers"][2]["constant"] is True
    assert "0" in spec["threadgroup_memory"]
    assert len(spec["textures"]) == 1
    assert "0" in spec["function_constants"] and "1" in spec["function_constants"]

    # 6. fc_matrix bounded to 4 and matches exact Python struct.pack + base64 encoding
    fcm = res[5]
    assert fcm["ok"] is True
    assert fcm["count"] == 4
    assert len(fcm["matrix"]) == 4
    first = fcm["matrix"][0]
    assert first["0"]["type"] == "bool"
    assert first["0"]["raw"] == base64.b64encode(struct.pack("<?", False)).decode("ascii")
    assert first["1"]["type"] == "int"
    assert first["1"]["raw"] == base64.b64encode(struct.pack("<i", 0)).decode("ascii")
