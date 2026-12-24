"""Wave 5B tests: strict `kernel-spec-v1.json` & `prove-v1.json` schemas, MSL struct field packing,
`LAUNCH.json` and `AirInfo` validation, `allow_abbrev=False`, and `--json` error envelopes."""
from __future__ import annotations

import argparse
import json
import struct
from pathlib import Path

import jsonschema
import pytest

from airlean import cli
from airlean.checks import kernel
from airlean.errors import TOOL, USAGE, ToolError, UsageError

REPO = Path(__file__).resolve().parents[2]
SCHEMAS = REPO / "docs" / "schema"


def _load_schema(name: str) -> dict:
    schema = json.loads((SCHEMAS / name).read_text(encoding="utf-8"))
    jsonschema.Draft202012Validator.check_schema(schema)
    return schema


# --------------------------------------------------------------------------- JSON Schemas

def test_kernel_spec_v1_schema_valid_and_invalid():
    schema = _load_schema("kernel-spec-v1.json")
    assert schema["$id"].endswith("/kernel-spec-v1.json")
    validator = jsonschema.Draft202012Validator(schema)

    # Committed example launch specs must validate cleanly.
    for ex_name in ("launch_bug.json", "launch_fixed.json"):
        doc = json.loads((REPO / "examples" / "shader_project" / ex_name).read_text(encoding="utf-8"))
        validator.validate(doc)

    # Full spec with constant struct fields, defines, fast_math, dispatch_kind, std.
    rich_spec = {
        "file": "shader.metal",
        "kernel": "gemm",
        "grid": [64, 64, 1],
        "threadgroup": "16x16x1",
        "dispatch_kind": "threads",
        "defines": {"TILE": 16, "USE_BIAS": None},
        "fast_math": False,
        "std": "metal3.2",
        "threadgroup_memory": {"0": 1024},
        "function_constants": {"0": "bool:true"},
        "buffers": [
            "a=64x64:float32:arange",
            {
                "name": "params",
                "index": 2,
                "constant": True,
                "access": "read_only",
                "type_name": "Params",
                "fields": [
                    {"name": "flags", "type": "u8", "value": 1},
                    {"name": "count", "type": "u32", "value": 64},
                    {"name": "scale", "type": "f16", "value": 1.5},
                    {"name": "bias", "type": "bf16", "value": 0.5},
                    {"name": "offset", "type": "float3", "value": [1.0, 2.0, 3.0]},
                ],
            },
        ],
    }
    validator.validate(rich_spec)

    # Invalid instances rejected by strict schema.
    invalid_cases = [
        {**rich_spec, "unknown_key": 123},                                        # additionalProperties: false
        {"kernel": "k", "grid": [0, 1, 1], "threadgroup": [1, 1, 1]},             # non-positive grid
        {"grid": [4], "threadgroup": [4]},                                        # missing required kernel
        {"kernel": "k", "grid": [4], "threadgroup": [4], "fast_math": "yes"},     # wrong fast_math type
        {
            "kernel": "k",
            "grid": [4],
            "threadgroup": [4],
            "buffers": [{"name": "p", "fields": [{"type": "float5", "value": 1}]}],  # invalid field type
        },
        {
            "kernel": "k",
            "grid": [4],
            "threadgroup": [4],
            "buffers": [{"name": "p", "hex": "00", "bogus": 1}],                  # unknown buffer key
        },
    ]
    for bad in invalid_cases:
        with pytest.raises(jsonschema.ValidationError):
            validator.validate(bad)


def test_prove_v1_schema_valid_and_invalid():
    schema = _load_schema("prove-v1.json")
    assert schema["$id"].endswith("/prove-v1.json")
    validator = jsonschema.Draft202012Validator(schema)

    valid_docs = [
        {
            "status": "proved",
            "kernel": "add_u32",
            "mode": "single",
            "certificate": "/tmp/cert",
            "manifest": "/tmp/cert/manifest.json",
            "vacuous": False,
            "intervals": 4,
            "dag_nodes": 128,
            "formula_nodes": 96,
            "obligations": 8,
            "samples_passed_req": 16,
            "times": {
                "symbolic_ms": 12,
                "samples_ms": 3,
                "blast_ms": 4,
                "sat_ms": 9,
                "check_ms": 2,
                "clauses": 420,
                "proof_bytes": 1024,
                "cache_hits": 0,
            },
        },
        {
            "status": "refuted",
            "kernel": "k1",
            "kernel2": "k2",
            "equiv": True,
            "uncompared": ["scratch"],
            "out_bytes": 16,
            "dag_nodes": 64,
            "obligations": 4,
            "samples_passed_req": 1,
            "counterexample": {
                "kind": "equiv-mismatch",
                "origin": "solver",
                "diff_buffers": ["out"],
                "inputs": {"a": {"slot": 0, "type": "u32", "hex": "01000000"}},
                "outputs1": {"out": {"slot": 1, "type": "u32", "hex": "02000000"}},
                "outputs2": {"out": {"slot": 1, "type": "u32", "hex": "03000000"}},
            },
            "gpu": "confirmed",
            "times": {"symbolic_ms": 5, "samples_ms": 1},
        },
        {
            "status": "partial",
            "kernel": "k",
            "mode": "only",
            "partial": True,
            "selected_slices": 1,
            "total_slices": 4,
            "reason": "checked 1 of 4 slices (--only); not a full proof",
            "slice_details": [
                {"index": 0, "label": "ensure[0]", "status": "valid", "ms": 3, "cached": False, "clauses": 42},
            ],
        },
        {
            "status": "unknown",
            "kernel": "k",
            "reason": "solver time limit",
        },
    ]
    for doc in valid_docs:
        validator.validate(doc)

    invalid_docs = [
        {"status": "maybe", "kernel": "k"},
        {"status": "proved", "extra_field": 1},
        {"status": "proved", "dag_nodes": -1},
        {"status": "refuted", "counterexample": {"kind": "bad-kind", "origin": "solver", "inputs": {}}},
    ]
    for bad in invalid_docs:
        with pytest.raises(jsonschema.ValidationError):
            validator.validate(bad)


# --------------------------------------------------------------------------- pack_struct_fields

def test_pack_struct_fields_msl_alignment_and_types():
    # u8 + u32: 1 byte + 3 zero padding bytes + 4 bytes = 8 bytes
    b1 = kernel.pack_struct_fields([
        {"name": "tag", "type": "u8", "value": 0xAB},
        {"name": "n", "type": "u32", "value": 0x11223344},
    ])
    assert len(b1) == 8
    assert b1 == struct.pack("<B3xI", 0xAB, 0x11223344)

    # u32 + u8: tail alignment pads to 8 bytes (max_align = 4)
    b2 = kernel.pack_struct_fields([
        {"type": "u32", "value": 7},
        {"type": "u8", "value": 3},
    ])
    assert len(b2) == 8
    assert b2 == struct.pack("<IB3x", 7, 3)

    # u8 + float3: 15-byte pre-pad to align 16, 12 bytes of floats + 4-byte vec3 sizeof padding = 32 bytes
    b3 = kernel.pack_struct_fields([
        {"type": "u8", "value": 1},
        {"type": "float3", "value": [1.0, 2.0, 3.0]},
    ])
    assert len(b3) == 32
    assert b3 == struct.pack("<B15x3f4x", 1, 1.0, 2.0, 3.0)

    # float3 + u8: next field starts at offset 16 (sizeof(float3) == 16), tail padded to 32 bytes
    b4 = kernel.pack_struct_fields([
        {"type": "float3", "value": [4.0, 5.0, 6.0]},
        {"type": "u8", "value": 9},
    ])
    assert len(b4) == 32
    assert b4 == struct.pack("<3f4xB15x", 4.0, 5.0, 6.0, 9)

    # f16 and bf16 exact encodings
    b5 = kernel.pack_struct_fields([
        {"type": "f16", "value": 1.5},
        {"type": "bf16", "value": 1.0},
        {"type": "bf16", "value": -2.0},
    ])
    assert b5 == struct.pack("<eHH", 1.5, 0x3F80, 0xC000)

    # All 22 supported MSL types pack without error.
    all_fields = [
        {"type": "bool", "value": True},
        {"type": "i8", "value": -5},
        {"type": "u8", "value": 250},
        {"type": "i16", "value": -1000},
        {"type": "u16", "value": 60000},
        {"type": "f16", "value": 0.5},
        {"type": "bf16", "value": 1.5},
        {"type": "i32", "value": -123456},
        {"type": "u32", "value": 123456},
        {"type": "f32", "value": 3.25},
        {"type": "i64", "value": -(1 << 40)},
        {"type": "u64", "value": 1 << 40},
        {"type": "f64", "value": 6.25},
        {"type": "float2", "value": [1.0, 2.0]},
        {"type": "float3", "value": [1.0, 2.0, 3.0]},
        {"type": "float4", "value": [1.0, 2.0, 3.0, 4.0]},
        {"type": "uint2", "value": [1, 2]},
        {"type": "uint3", "value": [1, 2, 3]},
        {"type": "uint4", "value": [1, 2, 3, 4]},
        {"type": "int2", "value": [-1, 2]},
        {"type": "int3", "value": [-1, 2, -3]},
        {"type": "int4", "value": [-1, 2, -3, 4]},
    ]
    packed_all = kernel.pack_struct_fields(all_fields)
    assert len(packed_all) % 16 == 0 and len(packed_all) > 0

    # Buffer object entry integration
    key, raw = kernel.buffer_entry_bytes({
        "name": "params",
        "constant": True,
        "fields": [{"type": "u8", "value": 1}, {"type": "u32", "value": 2}],
    })
    assert key == "params" and raw == struct.pack("<B3xI", 1, 2)


def test_pack_struct_fields_rejects_invalid():
    for bad in (
        [{"type": "float5", "value": [1, 2, 3, 4, 5]}],
        [{"type": "u8", "value": 300}],
        [{"type": "i32", "value": True}],
        [{"type": "bool", "value": 1}],
        [{"type": "float3", "value": [1.0, 2.0]}],
        [{"type": "u32", "value": 1, "extra": 0}],
        [{"type": "u32"}],
    ):
        with pytest.raises(UsageError):
            kernel.pack_struct_fields(bad)


# --------------------------------------------------------------------------- validate_launch_spec

def test_validate_launch_spec_valid_and_rejections(tmp_path: Path):
    good = {
        "file": "k.metal",
        "kernel": "my_k",
        "grid": [32, 1, 1],
        "threadgroup": [8, 1, 1],
        "dispatch_kind": "threads",
        "defines": {"N": "32"},
        "fast_math": False,
        "std": "metal3.2",
        "buffers": [
            "inp=32:float32:arange",
            {"name": "params", "index": 1, "constant": True, "fields": [{"type": "u32", "value": 32}]},
        ],
    }
    assert kernel.validate_launch_spec(good) is good

    # Unknown key raises UsageError with helpful hint.
    with pytest.raises(UsageError, match="unknown launch spec key"):
        kernel.validate_launch_spec({**good, "gridd": [8]})

    # Invalid grid (zero, negative, boolean, wrong length).
    for bad_grid in ([0, 1, 1], [-4], [True], [1, 2, 3, 4], "0x4"):
        with pytest.raises(UsageError):
            kernel.validate_launch_spec({**good, "grid": bad_grid})

    # Duplicate or negative buffer indices.
    with pytest.raises(UsageError, match="duplicate buffer index"):
        kernel.validate_launch_spec({
            **good,
            "buffers": [
                {"index": 0, "hex": "00000000"},
                {"index": 0, "hex": "01000000"},
            ],
        })
    with pytest.raises(UsageError, match="non-negative integer"):
        kernel.validate_launch_spec({**good, "buffers": [{"index": -1, "hex": "00"}]})

    # Invalid struct fields inside buffer object.
    with pytest.raises(UsageError):
        kernel.validate_launch_spec({
            **good,
            "buffers": [{"name": "p", "fields": [{"type": "bogus", "value": 1}]}],
        })

    # load_spec enforces validation on disk.
    bad_file = tmp_path / "bad_launch.json"
    bad_file.write_text(json.dumps({"kernel": "k", "grid": [4], "threadgroup": [4], "typo_key": 1}))
    with pytest.raises(UsageError, match="unknown launch spec key"):
        kernel.load_spec(bad_file)


# --------------------------------------------------------------------------- validate_spec_against_airinfo

def test_validate_spec_against_airinfo():
    air_info = {
        "parsed": True,
        "args": [
            {
                "index": 0,
                "kind": "buffer",
                "name": "inp",
                "type_name": "const float",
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
                "type_name": "float",
                "address_space": 1,
                "location_index": 1,
                "access": "write",
                "unused": False,
                "elem": "float",
            },
        ],
        "function_constants": [
            {"global": "USE_CLAMP", "type": "bool", "name": "USE_CLAMP", "index": 0},
            {"global": "OPT_MODE", "type": "uint", "name": "OPT_MODE", "index": 1, "optional": True},
        ],
    }

    # Matching spec yields zero warnings (optional FC index 1 may be omitted).
    clean_spec = {
        "kernel": "k",
        "grid": [8],
        "threadgroup": [8],
        "function_constants": {"0": "bool:true"},
        "buffers": [
            {"name": "inp", "shape": [8], "dtype": "float32", "access": "read_only", "type_name": "float"},
            {"name": "out", "shape": [8], "dtype": "float32", "access": "write_only", "type_name": "float"},
        ],
    }
    assert kernel.validate_spec_against_airinfo(clean_spec, air_info) == []

    # Missing required FC, access mismatch (read_only vs write_only), and type_name mismatch.
    bad_spec = {
        "kernel": "k",
        "grid": [8],
        "threadgroup": [8],
        "buffers": [
            {"name": "inp", "shape": [8], "dtype": "int32", "access": "write_only", "type_name": "int"},
            {"name": "out", "shape": [8], "dtype": "float32", "access": "read_only"},
        ],
    }
    warns = kernel.validate_spec_against_airinfo(bad_spec, air_info)
    assert any("missing required function_constant index 0" in w and "USE_CLAMP" in w for w in warns), warns
    assert not any("OPT_MODE" in w for w in warns), warns
    assert any("inp" in w and "access mismatch" in w for w in warns), warns
    assert any("out" in w and "access mismatch" in w for w in warns), warns
    assert any("inp" in w and "type_name mismatch" in w for w in warns), warns


# --------------------------------------------------------------------------- allow_abbrev=False

def test_allow_abbrev_false_on_all_parsers_and_rejects_prefixes(capsys):
    root = cli.build_parser()
    visited: list[argparse.ArgumentParser] = []

    def walk(p: argparse.ArgumentParser) -> None:
        if p in visited:
            return
        visited.append(p)
        assert p.allow_abbrev is False, f"{p.prog} has allow_abbrev=True"
        for act in p._actions:
            if isinstance(act, argparse._SubParsersAction):
                for child in act.choices.values():
                    walk(child)

    walk(root)
    assert len(visited) > 20

    for truncated_argv in (
        ["check", "--tim", "5", "-c", "pass"],
        ["analyze", "r.jsonl", "--no-g"],
        ["kernel", "k.metal", "--gr", "4"],
        ["prove", "k.metal", "s.spec", "--tim", "10"],
        ["record", "out.jsonl", "--tim", "5", "-c", "pass"],
    ):
        with pytest.raises(SystemExit) as exc:
            cli.main(truncated_argv)
        assert exc.value.code == USAGE
        capsys.readouterr()


# --------------------------------------------------------------------------- --json structured error envelope

def test_json_error_envelope_usage_and_tool_errors(monkeypatch, capsys, tmp_path: Path):
    # 1. UsageError with bare --json -> stdout JSON envelope, exit 2.
    rc = cli.main(["analyze", str(tmp_path / "missing.jsonl"), "--json"])
    assert rc == USAGE
    out, err = capsys.readouterr()
    assert err == ""
    doc = json.loads(out)
    assert doc == {
        "schema": "airlean-error-v1",
        "status": "error",
        "error": {
            "type": "UsageError",
            "message": f"no recording at {tmp_path / 'missing.jsonl'}",
            "exit_code": 2,
        },
    }

    # 2. UsageError with --json - -> stdout JSON envelope, exit 2.
    rc = cli.main(["analyze", str(tmp_path / "missing.jsonl"), "--json", "-"])
    assert rc == USAGE
    out, err = capsys.readouterr()
    assert err == ""
    doc2 = json.loads(out)
    assert doc2["schema"] == "airlean-error-v1"
    assert doc2["error"]["type"] == "UsageError"
    assert doc2["error"]["exit_code"] == 2

    # 3. ToolError with --json -> stdout JSON envelope, exit 4.
    def _boom(_a):
        raise ToolError("Metal toolchain missing")

    monkeypatch.setattr(cli, "cmd_analyze", _boom)
    rc = cli.main(["analyze", "r.jsonl", "--json"])
    assert rc == TOOL
    out, err = capsys.readouterr()
    assert err == ""
    doc3 = json.loads(out)
    assert doc3 == {
        "schema": "airlean-error-v1",
        "status": "error",
        "error": {
            "type": "ToolError",
            "message": "Metal toolchain missing",
            "exit_code": 4,
        },
    }

    # 4. ToolError with --json FILE -> stderr JSON envelope (stdout clean), exit 4.
    out_file = tmp_path / "out.json"
    rc = cli.main(["analyze", "r.jsonl", "--json", str(out_file)])
    assert rc == TOOL
    out, err = capsys.readouterr()
    assert out == ""
    doc4 = json.loads(err)
    assert doc4["schema"] == "airlean-error-v1"
    assert doc4["error"]["type"] == "ToolError"
    assert doc4["error"]["exit_code"] == 4

    # 5. Non-`--json` plain-text error output remains 100% unchanged.
    rc = cli.main(["analyze", "r.jsonl"])
    assert rc == TOOL
    out, err = capsys.readouterr()
    assert out == ""
    assert err == "airlean: tool failure: Metal toolchain missing\n"

    # 6. `--json` after `--` belongs to the child program, NOT AIRLean's error envelope.
    rc = cli.main(["check", "--", "/usr/bin/python3", "--json"])
    assert rc == USAGE
    out, err = capsys.readouterr()
    assert out == ""
    assert err.startswith("airlean: error:")
