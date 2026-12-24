"""Read-only Model Context Protocol (MCP) stdio server (`airlean mcp`).

Implements JSON-RPC 2.0 over stdio using Python's standard library only. Supports both standard
MCP newline-delimited JSON (NDJSON) and `Content-Length`-framed input, replying in whichever
framing each request used.

Security: strictly read/check-only. Exposes only ten diagnostic/checking tools (`doctor`,
`kernel`, `analyze`, `explain`, `verify`, `prove`, `prove_equiv`, `capture_spec`, `check_report`,
`verify_opt`) and never executes arbitrary shell commands or user programs (and `capture_spec` runs
inside its existing isolated subprocess sandbox). Tool handlers execute with `sys.stdout` redirected
so accidental `print()` calls in wrapped APIs can never corrupt the JSON-RPC stdio stream.
"""
from __future__ import annotations

import contextlib
import io
import json
import sys
import tempfile
from pathlib import Path
from typing import Any

from airlean.dispatch import CONFIRMED, DEFINITE, SUSPECT
from airlean.errors import FINDINGS, OK, UNTRUSTED, UsageError, exit_code

PROTOCOL_VERSION = "2024-11-05"
SUPPORTED_PROTOCOL_VERSIONS = ("2024-11-05", "2025-03-26", "2025-06-18")

PARSE_ERROR = -32700
INVALID_REQUEST = -32600
METHOD_NOT_FOUND = -32601
INVALID_PARAMS = -32602

TOOLS: list[dict[str, Any]] = [
    {
        "name": "doctor",
        "description": (
            "Run AIRLean environment diagnostics (Metal toolchain, Apple silicon GPU, "
            "hardware profile match, recorder build, Lean 4 deciders, CaDiCaL, sandbox, "
            "and optional live canary probes)."
        ),
        "inputSchema": {
            "type": "object",
            "properties": {
                "probes": {
                    "type": "boolean",
                    "description": "Also run live GPU validation, ordering, and Stage B canary probes.",
                    "default": False,
                },
            },
            "additionalProperties": False,
        },
    },
    {
        "name": "kernel",
        "description": (
            "Check a single standalone Metal compute kernel from a .metal/.metallib file "
            "or inline Metal source string without running a user program."
        ),
        "inputSchema": {
            "type": "object",
            "properties": {
                "path": {
                    "type": "string",
                    "description": "Path to a .metal source file or .metallib binary (mutually exclusive with source).",
                },
                "source": {
                    "type": "string",
                    "description": "Inline Metal Shading Language source code (mutually exclusive with path).",
                },
                "kernel": {
                    "type": "string",
                    "description": "Name of the Metal compute kernel function to check.",
                },
                "grid": {
                    "description": "Grid dimensions (threads), e.g. '64', '64,1,1', or [64, 1, 1].",
                    "oneOf": [
                        {"type": "string"},
                        {"type": "array", "items": {"type": "integer", "minimum": 1}, "minItems": 1, "maxItems": 3},
                    ],
                },
                "threadgroup": {
                    "description": "Threadgroup dimensions, e.g. '64', '64,1,1', or [64, 1, 1].",
                    "oneOf": [
                        {"type": "string"},
                        {"type": "array", "items": {"type": "integer", "minimum": 1}, "minItems": 1, "maxItems": 3},
                    ],
                },
                "buffers": {
                    "description": (
                        "Buffer bindings as ['NAME=SHAPE:DTYPE[:FILL]', ...] or "
                        "{'NAME': 'SHAPE:DTYPE[:FILL]'}."
                    ),
                    "oneOf": [
                        {"type": "array", "items": {"type": "string"}},
                        {"type": "object", "additionalProperties": {"type": "string"}},
                    ],
                },
                "no_gpu": {
                    "type": "boolean",
                    "description": "Disable Stage A GPU replay and run Stage B (Lean evaluator) only.",
                    "default": False,
                },
                "stage": {
                    "type": "string",
                    "enum": ["all", "a", "b"],
                    "description": "Analysis stage to run: 'all' (default), 'a' (GPU only), or 'b' (Lean only).",
                    "default": "all",
                },
            },
            "required": ["kernel"],
            "additionalProperties": False,
        },
    },
    {
        "name": "analyze",
        "description": (
            "Analyse an existing AIRLean recording (.jsonl) and return structured findings, "
            "coverage, status, and summary counts."
        ),
        "inputSchema": {
            "type": "object",
            "properties": {
                "recording": {
                    "type": "string",
                    "description": "Path to an existing AIRLean recording (.jsonl).",
                },
                "no_gpu": {
                    "type": "boolean",
                    "description": "Disable Stage A GPU replay.",
                    "default": False,
                },
                "stage": {
                    "type": "string",
                    "enum": ["all", "a", "b", "hazard"],
                    "description": "Stages to run: 'all' (default), 'a' (GPU), 'b' (Lean), or 'hazard'.",
                    "default": "all",
                },
                "seq": {
                    "type": "integer",
                    "minimum": 0,
                    "description": "Analyse only the dispatch(es) with this sequence number.",
                },
                "max_launches": {
                    "type": "integer",
                    "minimum": 1,
                    "description": "Limit analysis to at most the first N recorded launches.",
                },
            },
            "required": ["recording"],
            "additionalProperties": False,
        },
    },
    {
        "name": "explain",
        "description": (
            "Explain a Stage B finding from a recording (.jsonl) with its witness thread's "
            "instruction trace and optional Lean-verified advisory AIR patch."
        ),
        "inputSchema": {
            "type": "object",
            "properties": {
                "recording": {
                    "type": "string",
                    "description": "Path to an existing AIRLean recording (.jsonl).",
                },
                "seq": {
                    "type": "integer",
                    "minimum": 0,
                    "description": "Dispatch sequence number containing the finding.",
                },
                "finding": {
                    "type": "integer",
                    "minimum": 0,
                    "description": "0-based finding index within the dispatch (default 0).",
                    "default": 0,
                },
                "patch": {
                    "type": "boolean",
                    "description": "Attempt to synthesize and verify an advisory AIR patch.",
                    "default": False,
                },
                "last": {
                    "type": "integer",
                    "minimum": 1,
                    "description": "Maximum number of witness trace instructions to return.",
                    "default": 30,
                },
                "causal_slice": {
                    "type": "boolean",
                    "description": "Include a minimal backward data/sync causal slice to the fault.",
                    "default": False,
                },
            },
            "required": ["recording", "seq"],
            "additionalProperties": False,
        },
    },
    {
        "name": "verify",
        "description": (
            "Independently re-verify one or more AIRLean witness certificate JSON files "
            "in Lean (`airlean-check`)."
        ),
        "inputSchema": {
            "type": "object",
            "properties": {
                "paths": {
                    "type": "array",
                    "items": {"type": "string"},
                    "minItems": 1,
                    "description": "List of witness certificate JSON file paths to verify.",
                },
                "rcp": {
                    "type": "string",
                    "description": "Optional path to a reciprocal hardware table file.",
                },
                "recording": {
                    "type": "string",
                    "description": "Optional override path to the recording referenced by the certificate(s).",
                },
            },
            "required": ["paths"],
            "additionalProperties": False,
        },
    },
    {
        "name": "prove",
        "description": (
            "Formally verify a Metal/AIR kernel against a specification in Lean (`proveCheck` + "
            "verified LRAT). Strictly read/check-only: accepts file paths or inline source/spec text "
            "and never writes user files."
        ),
        "inputSchema": {
            "type": "object",
            "properties": {
                "source": {
                    "type": "string",
                    "description": "Path to a .metal/.ll file or inline Metal/AIR source code.",
                },
                "spec": {
                    "type": "string",
                    "description": "Path to a .spec file or inline specification text.",
                },
                "kernel": {
                    "type": "string",
                    "description": "Optional kernel name override applied to a temporary copy of the spec.",
                },
                "only": {
                    "type": "array",
                    "items": {"type": "string"},
                    "description": "Optional goal-slice filter patterns.",
                },
                "samples": {
                    "type": "integer",
                    "minimum": 0,
                    "description": "Number of concrete random samples before SAT solving (default 16).",
                    "default": 16,
                },
                "timeout": {
                    "type": "integer",
                    "minimum": 1,
                    "description": "Solver timeout in seconds (default 60).",
                    "default": 60,
                },
                "seed": {
                    "type": "integer",
                    "description": "Random seed for concrete sampling (default 1).",
                    "default": 1,
                },
                "gpu": {
                    "type": "boolean",
                    "description": "When true and status is 'refuted', replay the counterexample on the GPU.",
                    "default": False,
                },
                "defines": {
                    "type": "array",
                    "items": {"type": "string"},
                    "description": "Optional preprocessor macro definitions ('NAME' or 'NAME=VAL') for .metal.",
                },
                "max_unroll": {
                    "type": "integer",
                    "minimum": 1,
                    "description": "Optional loop unroll bound passed to proveCheck.",
                },
            },
            "required": ["source", "spec"],
            "additionalProperties": False,
        },
    },
    {
        "name": "prove_equiv",
        "description": (
            "Formally prove bit-exact equivalence between two Metal/AIR kernels in Lean "
            "(`proveCheck --equiv`) and return structured JSON with decoded counterexample buffers."
        ),
        "inputSchema": {
            "type": "object",
            "properties": {
                "source": {
                    "type": "string",
                    "description": "Primary .metal/.ll file path or inline Metal/AIR source code.",
                },
                "source1": {
                    "type": "string",
                    "description": "Alias for 'source' (primary kernel source).",
                },
                "source2": {
                    "type": "string",
                    "description": "Second .metal/.ll file path or inline Metal/AIR source code to compare.",
                },
                "equiv": {
                    "type": "string",
                    "description": "Alias for 'source2' (second kernel source).",
                },
                "spec": {
                    "type": "string",
                    "description": "Path to a .spec file or inline specification text defining launch & buffers.",
                },
                "kernel": {
                    "type": "string",
                    "description": "Optional primary kernel name override.",
                },
                "kernel2": {
                    "type": "string",
                    "description": "Optional kernel name in source2 when it differs from the primary kernel.",
                },
                "uncompared": {
                    "type": "array",
                    "items": {"type": "string"},
                    "description": "Optional buffer names excluded from equivalence comparison.",
                },
                "only": {
                    "type": "array",
                    "items": {"type": "string"},
                    "description": "Optional goal-slice filter patterns.",
                },
                "samples": {
                    "type": "integer",
                    "minimum": 0,
                    "description": "Number of concrete random samples before SAT solving (default 16).",
                    "default": 16,
                },
                "timeout": {
                    "type": "integer",
                    "minimum": 1,
                    "description": "Solver timeout in seconds (default 60).",
                    "default": 60,
                },
                "seed": {
                    "type": "integer",
                    "description": "Random seed for concrete sampling (default 1).",
                    "default": 1,
                },
                "gpu": {
                    "type": "boolean",
                    "description": "When true and status is 'refuted', replay the counterexample on the GPU.",
                    "default": False,
                },
                "defines": {
                    "type": "array",
                    "items": {"type": "string"},
                    "description": "Optional preprocessor macro definitions ('NAME' or 'NAME=VAL') for .metal.",
                },
                "max_unroll": {
                    "type": "integer",
                    "minimum": 1,
                    "description": "Optional loop unroll bound passed to proveCheck.",
                },
            },
            "required": ["spec"],
            "additionalProperties": False,
        },
    },
    {
        "name": "capture_spec",
        "description": (
            "Capture a candidate `airlean prove` specification from a Python/NumPy or stateless "
            "torch.nn.Module reference inside an isolated, rlimit-capped subprocess sandbox and "
            "cross-check it on concrete random samples."
        ),
        "inputSchema": {
            "type": "object",
            "properties": {
                "fn_source": {
                    "type": "string",
                    "description": "Python/NumPy or stateless torch.nn.Module reference source code.",
                },
                "inputs": {
                    "type": "object",
                    "description": (
                        "Mapping of buffer name -> [slot, dtype, count_or_shape[, inout]] or "
                        "{slot, dtype, shape, inout}."
                    ),
                },
                "kernel": {
                    "type": "string",
                    "description": "Target Metal compute kernel name.",
                },
                "grid": {
                    "description": "Grid dimensions (threads), e.g. 64 or [64, 1, 1].",
                    "oneOf": [
                        {"type": "integer", "minimum": 1},
                        {"type": "array", "items": {"type": "integer", "minimum": 1}, "minItems": 1, "maxItems": 3},
                    ],
                },
                "threadgroup": {
                    "description": "Threadgroup dimensions, e.g. 64 or [64, 1, 1].",
                    "oneOf": [
                        {"type": "integer", "minimum": 1},
                        {"type": "array", "items": {"type": "integer", "minimum": 1}, "minItems": 1, "maxItems": 3},
                    ],
                },
                "output_name": {
                    "type": "string",
                    "description": "Output buffer name (or prefix for tuple outputs, default 'out').",
                    "default": "out",
                },
                "output_slot": {
                    "type": "integer",
                    "minimum": 0,
                    "description": "Optional starting buffer slot for output buffer(s).",
                },
                "inout": {
                    "description": "Optional bool or list of input buffer names mutated in place.",
                    "oneOf": [
                        {"type": "boolean"},
                        {"type": "array", "items": {"type": "string"}},
                    ],
                },
                "backend": {
                    "type": "string",
                    "enum": ["auto", "symarray", "torch"],
                    "description": "Capture backend: 'auto' (default), 'symarray', or 'torch'.",
                    "default": "auto",
                },
                "samples": {
                    "type": "integer",
                    "minimum": 0,
                    "description": "Number of concrete cross-check samples (default 8).",
                    "default": 8,
                },
                "seed": {
                    "type": "integer",
                    "description": "Random seed for cross-check samples (default 1).",
                    "default": 1,
                },
                "timeout": {
                    "type": "number",
                    "minimum": 0.1,
                    "maximum": 120.0,
                    "description": "Isolated subprocess timeout in seconds (default 15.0).",
                    "default": 15.0,
                },
                "extract_requires": {
                    "type": "boolean",
                    "description": "Also statically propose candidate `require` guards from fn_source.",
                    "default": False,
                },
            },
            "required": ["fn_source", "inputs", "kernel", "grid", "threadgroup"],
            "additionalProperties": False,
        },
    },
    {
        "name": "check_report",
        "description": (
            "Deterministically fact-check an agent-generated Markdown report against an authoritative "
            "Lean-decided `airlean-findings` JSON document to detect count mismatches, overstated "
            "verdicts, unknown assumption IDs, or ungrounded kernel claims."
        ),
        "inputSchema": {
            "type": "object",
            "properties": {
                "report_markdown": {
                    "type": "string",
                    "description": "Markdown report text to fact-check.",
                },
                "findings_doc": {
                    "type": "object",
                    "description": (
                        "Authoritative `airlean-findings` JSON object (mutually exclusive with findings_path)."
                    ),
                },
                "findings_path": {
                    "type": "string",
                    "description": (
                        "Path to an `airlean-findings` JSON file (mutually exclusive with findings_doc)."
                    ),
                },
            },
            "required": ["report_markdown"],
            "additionalProperties": False,
        },
    },
    {
        "name": "verify_opt",
        "description": (
            "Verify an optimized candidate Metal/AIR kernel against a baseline kernel for AI "
            "auto-optimization loops (Lean static lint -> Stage B safety -> concrete differential -> "
            "Lean proveCheck --equiv -> Lean OptGate verdict) with actionable repair feedback."
        ),
        "inputSchema": {
            "type": "object",
            "properties": {
                "baseline": {
                    "type": "string",
                    "description": "Baseline .metal/.ll file path or inline Metal/AIR source code.",
                },
                "candidate": {
                    "type": "string",
                    "description": "Candidate optimized .metal/.ll file path or inline Metal/AIR source code.",
                },
                "kernel": {
                    "type": "string",
                    "description": "Baseline Metal kernel entry point name.",
                },
                "kernel2": {
                    "type": "string",
                    "description": "Optional candidate kernel entry point name (defaults to kernel).",
                },
                "grid": {
                    "description": "Grid dimensions (threads), e.g. 64, '64,1,1', or [64, 1, 1].",
                    "oneOf": [
                        {"type": "integer", "minimum": 1},
                        {"type": "string"},
                        {"type": "array", "items": {"type": "integer", "minimum": 1}, "minItems": 1, "maxItems": 3},
                    ],
                },
                "threadgroup": {
                    "description": "Threadgroup dimensions, e.g. 64, '64,1,1', or [64, 1, 1].",
                    "oneOf": [
                        {"type": "integer", "minimum": 1},
                        {"type": "string"},
                        {"type": "array", "items": {"type": "integer", "minimum": 1}, "minItems": 1, "maxItems": 3},
                    ],
                },
                "buffers": {
                    "description": "Buffer bindings as ['NAME=SHAPE:DTYPE[:FILL]', ...] or {'NAME': 'SHAPE:DTYPE[:FILL]'}.",
                    "oneOf": [
                        {"type": "array", "items": {"type": "string"}},
                        {"type": "object", "additionalProperties": {"type": "string"}},
                    ],
                },
                "mode": {
                    "type": "string",
                    "enum": ["strict", "fast"],
                    "description": "Gate policy: 'strict' (default, requires Lean proof) or 'fast'.",
                    "default": "strict",
                },
                "equiv_tier": {
                    "type": "string",
                    "enum": ["bit-exact", "ideal-real"],
                    "description": "Equivalence tier: 'bit-exact' (default) or opt-in 'ideal-real'.",
                    "default": "bit-exact",
                },
                "spec": {
                    "type": "string",
                    "description": "Optional .spec file path or inline spec text (auto-generated when omitted).",
                },
                "extra_shapes": {
                    "type": "array",
                    "items": {
                        "type": "array",
                        "minItems": 2,
                        "maxItems": 2,
                    },
                    "description": "Optional list of [grid, threadgroup] edge/tail shapes to check in Tiers 1-2.",
                },
                "uncompared": {
                    "type": "array",
                    "items": {"type": "string"},
                    "description": "Optional scratch buffer names excluded from comparison.",
                },
                "defines": {
                    "type": "array",
                    "items": {"type": "string"},
                    "description": "Optional preprocessor macro definitions for baseline (and candidate).",
                },
                "defines2": {
                    "type": "array",
                    "items": {"type": "string"},
                    "description": "Optional preprocessor macro definitions for candidate only.",
                },
                "timeout": {
                    "type": "integer",
                    "minimum": 1,
                    "description": "Per-stage timeout in seconds (default 60).",
                    "default": 60,
                },
                "samples": {
                    "type": "integer",
                    "minimum": 0,
                    "description": "Random concrete samples before SAT solving (default 16).",
                    "default": 16,
                },
                "seed": {
                    "type": "integer",
                    "description": "Random seed (default 1).",
                    "default": 1,
                },
                "max_unroll": {
                    "type": "integer",
                    "minimum": 1,
                    "description": "Optional symbolic loop unroll bound.",
                },
                "reject_suspect": {
                    "type": "boolean",
                    "description": "Also reject on SUSPECT safety findings.",
                    "default": False,
                },
                "reject_precision_risk": {
                    "type": "boolean",
                    "description": "Also reject on PrecisionLint risks.",
                    "default": False,
                },
                "skip_prove": {
                    "type": "boolean",
                    "description": "Skip Tier 3 formal proof (for fast pre-filtering with mode='fast').",
                    "default": False,
                },
            },
            "required": ["baseline", "candidate", "kernel", "grid", "threadgroup", "buffers"],
            "additionalProperties": False,
        },
    },
]


# --------------------------------------------------------------------------- argument helpers

def _req_str(args: dict[str, Any], key: str) -> str:
    val = args.get(key)
    if not isinstance(val, str) or not val.strip():
        raise UsageError(f"missing or invalid required string argument {key!r}")
    return val


def _opt_str(args: dict[str, Any], key: str) -> str | None:
    if key not in args or args[key] is None:
        return None
    val = args[key]
    if not isinstance(val, str):
        raise UsageError(f"argument {key!r} must be a string")
    return val


def _opt_bool(args: dict[str, Any], key: str, default: bool) -> bool:
    if key not in args or args[key] is None:
        return default
    val = args[key]
    if not isinstance(val, bool):
        raise UsageError(f"argument {key!r} must be a boolean")
    return val


def _opt_int(args: dict[str, Any], key: str, default: int | None, *, min_value: int | None = None) -> int | None:
    if key not in args or args[key] is None:
        return default
    val = args[key]
    if isinstance(val, bool) or not isinstance(val, int):
        raise UsageError(f"argument {key!r} must be an integer")
    if min_value is not None and val < min_value:
        raise UsageError(f"argument {key!r} must be >= {min_value}")
    return val


def _req_int(args: dict[str, Any], key: str, *, min_value: int | None = None) -> int:
    val = _opt_int(args, key, None, min_value=min_value)
    if val is None:
        raise UsageError(f"missing required integer argument {key!r}")
    return val


def _opt_float(
    args: dict[str, Any],
    key: str,
    default: float,
    *,
    min_value: float | None = None,
    max_value: float | None = None,
) -> float:
    if key not in args or args[key] is None:
        return default
    val = args[key]
    if isinstance(val, bool) or not isinstance(val, (int, float)):
        raise UsageError(f"argument {key!r} must be a number")
    fval = float(val)
    if min_value is not None and fval < min_value:
        raise UsageError(f"argument {key!r} must be >= {min_value}")
    if max_value is not None and fval > max_value:
        raise UsageError(f"argument {key!r} must be <= {max_value}")
    return fval


def _opt_str_list(args: dict[str, Any], key: str) -> list[str] | None:
    if key not in args or args[key] is None:
        return None
    val = args[key]
    if not isinstance(val, list):
        raise UsageError(f"argument {key!r} must be a list of strings")
    out: list[str] = []
    for item in val:
        if not isinstance(item, str) or not item.strip():
            raise UsageError(f"each entry in {key!r} must be a non-empty string")
        out.append(item)
    return out


def _apply_kernel_override(spec_text: str, kernel_name: str) -> str:
    cleaned = kernel_name.strip()
    if not cleaned or any(ch.isspace() for ch in cleaned):
        raise UsageError(f"invalid kernel name {kernel_name!r}")
    lines = spec_text.splitlines()
    replaced = False
    out_lines: list[str] = []
    for line in lines:
        head = line.split("#", 1)[0].strip().split()
        if head and head[0] == "kernel":
            out_lines.append(f"kernel {cleaned}")
            replaced = True
        else:
            out_lines.append(line)
    if not replaced:
        out_lines.insert(0, f"kernel {cleaned}")
    return "\n".join(out_lines) + "\n"


def _materialize_source_arg(stack: contextlib.ExitStack, raw: str, label: str) -> Path:
    """Resolve a path or inline Metal/AIR source string into a readable Path (cleaned up by `stack`)."""
    if "\n" not in raw and Path(raw).is_file():
        return Path(raw)
    looks_inline = (
        "\n" in raw
        or "kernel " in raw
        or "#include" in raw
        or "define " in raw
        or "target triple" in raw
    )
    if not looks_inline:
        raise UsageError(f"{label} file not found: {raw}")
    is_air = ("define " in raw or "target triple" in raw) and "kernel " not in raw
    suffix = ".ll" if is_air else ".metal"
    tmp_dir = Path(stack.enter_context(tempfile.TemporaryDirectory(prefix="airlean-mcp-prove-")))
    fpath = tmp_dir / f"{label}{suffix}"
    fpath.write_text(raw, encoding="utf-8")
    return fpath


def _materialize_spec_arg(
    stack: contextlib.ExitStack,
    raw: str,
    kernel_override: str | None,
) -> Path:
    """Resolve a `.spec` file path or inline spec text into a readable Path without modifying user files."""
    if "\n" not in raw and Path(raw).is_file():
        if kernel_override is None:
            return Path(raw)
        spec_text = Path(raw).read_text(encoding="utf-8")
    else:
        stripped = raw.lstrip()
        looks_inline = (
            "\n" in raw
            or stripped.startswith(("kernel ", "grid ", "threadgroup ", "buffer ", "ensure ", "require "))
        )
        if not looks_inline:
            raise UsageError(f"spec file not found: {raw}")
        spec_text = raw
    if kernel_override is not None:
        spec_text = _apply_kernel_override(spec_text, kernel_override)
    tmp_dir = Path(stack.enter_context(tempfile.TemporaryDirectory(prefix="airlean-mcp-spec-")))
    spath = tmp_dir / "check.spec"
    spath.write_text(spec_text, encoding="utf-8")
    return spath


def _decode_counterexample(cex: dict[str, Any]) -> dict[str, Any]:
    """Decode typed scalar arrays for every hex buffer table in a `proveCheck` counterexample."""
    from airlean.checks import prove as prove_mod

    decoded: dict[str, Any] = {}
    for section in ("inputs", "outputs", "outputs1", "outputs2"):
        tbl = cex.get(section)
        if not isinstance(tbl, dict):
            continue
        sec_out: dict[str, Any] = {}
        for name, entry in tbl.items():
            if not isinstance(entry, dict):
                continue
            vals, trunc = prove_mod.decode_buffer_hex(str(entry.get("hex", "")), str(entry.get("type", "")))
            sec_out[name] = {
                "slot": entry.get("slot"),
                "type": entry.get("type"),
                "values": vals,
                "truncated": trunc,
            }
        if sec_out:
            decoded[section] = sec_out
    return decoded


def _stage_flags(stage: str | None, *, no_gpu: bool, allow_hazard: bool) -> tuple[bool, bool, bool]:
    """Resolve `(gpu, sem, hazard)` flags from `stage` and `no_gpu`."""
    raw = (stage or "all").strip().lower()
    if raw in ("all", "both"):
        return (not no_gpu, True, allow_hazard)
    if raw in ("a", "gpu"):
        return (not no_gpu, False, False)
    if raw in ("b", "sem"):
        return (False, True, False)
    if allow_hazard and raw == "hazard":
        return (False, False, True)
    valid = "all, a, b, hazard" if allow_hazard else "all, a, b"
    raise UsageError(f"unknown stage {stage!r}; expected one of: {valid}")


def _analysis_to_dict(res: Any) -> dict[str, Any]:
    """Serialize an `airlean.analyze.Analysis` into a compact structured JSON dict."""
    from airlean.engine.findings import group_findings
    from airlean.report.output import KIND_CWE, finding_fingerprint

    groups = {id(f): i for i, g in enumerate(group_findings(res.findings), 1) for f in g}
    findings: list[dict[str, Any]] = []
    for f in res.findings:
        row = dict(
            f.to_dict(),
            group=groups[id(f)],
            fingerprint=finding_fingerprint(f),
        )
        if f.kind in KIND_CWE:
            row["cwe"], row["security_severity"] = KIND_CWE[f.kind]
        findings.append(row)

    ec = exit_code(res.findings, res.status)
    cov = res.coverage.to_dict()
    return {
        "exit_code": int(ec),
        "summary": {
            "total_findings": len(findings),
            "confirmed": sum(1 for f in res.findings if f.tier == CONFIRMED),
            "definite": sum(1 for f in res.findings if f.tier == DEFINITE),
            "suspect": sum(1 for f in res.findings if f.tier == SUSPECT),
            "launches": cov.get("launches", 0),
            "full": cov.get("full", 0),
        },
        "findings": findings,
        "coverage": cov,
        "not_analysed": [{"kernel": k, "reason": r} for k, r in sorted(set(res.not_analysed))],
        "status": {
            "tool_failures": list(res.status.tool_failures),
            "untrusted": list(res.status.untrusted),
            "interrupted": bool(res.status.interrupted),
            "notes": res.status.notes(),
        },
        "stats": dict(sorted(res.stats.items())),
    }


# --------------------------------------------------------------------------- tool handlers

def _tool_doctor(args: dict[str, Any]) -> dict[str, Any]:
    from airlean.tools import doctor

    probes = _opt_bool(args, "probes", False)
    checks, code = doctor.collect(with_probes=probes)
    return doctor.to_document(checks, code)


def _tool_kernel(args: dict[str, Any]) -> dict[str, Any]:
    from airlean.analyze import Options, run_pipeline
    from airlean.checks import kernel as kcheck

    path_arg = _opt_str(args, "path")
    source_arg = _opt_str(args, "source")
    if bool(path_arg) == bool(source_arg):
        raise UsageError("provide exactly one of 'path' or 'source'")
    kernel_name = _req_str(args, "kernel")
    no_gpu = _opt_bool(args, "no_gpu", False)
    stage = _opt_str(args, "stage")
    run_gpu, run_sem, _ = _stage_flags(stage, no_gpu=no_gpu, allow_hazard=False)

    grid_raw = args.get("grid")
    grid = kcheck._parse_dims_value(grid_raw, "grid") if grid_raw is not None else (64, 1, 1)
    tg_raw = args.get("threadgroup")
    threadgroup = (
        kcheck._parse_dims_value(tg_raw, "threadgroup")
        if tg_raw is not None
        else (min(grid[0], 64), 1, 1)
    )

    raw_bufs = args.get("buffers")
    buf_specs: list[str] = []
    if raw_bufs is None:
        buf_specs = []
    elif isinstance(raw_bufs, list):
        for item in raw_bufs:
            if not isinstance(item, str):
                raise UsageError("each entry in 'buffers' list must be a string 'NAME=SHAPE:DTYPE[:FILL]'")
            buf_specs.append(item)
    elif isinstance(raw_bufs, dict):
        for bname, bspec in raw_bufs.items():
            if not isinstance(bname, str) or not isinstance(bspec, str):
                raise UsageError("'buffers' object must map buffer name strings to 'SHAPE:DTYPE[:FILL]' strings")
            buf_specs.append(f"{bname}={bspec}")
    else:
        raise UsageError("'buffers' must be a list of strings or an object mapping buffer names to specs")
    buf_pairs = [kcheck.buffer_bytes(spec) for spec in buf_specs]

    with contextlib.ExitStack() as stack:
        if source_arg is not None:
            tmp_dir = Path(stack.enter_context(tempfile.TemporaryDirectory(prefix="airlean-mcp-kernel-")))
            fpath = tmp_dir / "kernel.metal"
            fpath.write_text(source_arg, encoding="utf-8")
        else:
            assert path_arg is not None
            fpath = Path(path_arg)
            if not fpath.is_file():
                raise UsageError(f"kernel file not found: {path_arg}")

        dispatch = kcheck.build_dispatch(fpath, kernel_name, grid, threadgroup, buf_pairs)
        res = run_pipeline(
            [dispatch],
            None,
            Options(
                gpu=run_gpu,
                sem=run_sem,
                hazard=False,
                diffexec=False,
                diffexec_sample=0,
                workers=1,
                canaries=False,
            ),
        )
    doc = _analysis_to_dict(res)
    doc["kernel"] = kernel_name
    doc["grid"] = list(grid)
    doc["threadgroup"] = list(threadgroup)
    return doc


def _tool_analyze(args: dict[str, Any]) -> dict[str, Any]:
    from airlean.analyze import Options, run_pipeline
    from airlean.dispatch import load_jsonl

    recording = _req_str(args, "recording")
    rec_path = Path(recording)
    if not rec_path.is_file():
        raise UsageError(f"recording not found: {recording}")

    no_gpu = _opt_bool(args, "no_gpu", False)
    stage = _opt_str(args, "stage")
    run_gpu, run_sem, run_hazard = _stage_flags(stage, no_gpu=no_gpu, allow_hazard=True)
    seq = _opt_int(args, "seq", None, min_value=0)
    max_launches = _opt_int(args, "max_launches", None, min_value=1)

    ds = load_jsonl(str(rec_path))
    only: set[Any] | None = None
    if seq is not None:
        matches = [d for d in ds if d.seq == seq]
        if not matches:
            raise UsageError(f"no dispatch with seq {seq} in {recording}")
        if max_launches is not None:
            matches = matches[:max_launches]
        only = {d.key() for d in matches}
    elif max_launches is not None:
        only = {d.key() for d in ds[:max_launches]}

    res = run_pipeline(
        ds,
        str(rec_path),
        Options(
            gpu=run_gpu,
            sem=run_sem,
            hazard=run_hazard,
            diffexec=False,
            diffexec_sample=0,
            workers=1,
            canaries=False,
            only=only,
        ),
    )
    if not res.coverage.launches and not res.status.untrusted:
        res.status.untrusted.append("nothing was recorded")
    doc = _analysis_to_dict(res)
    doc["recording"] = recording
    return doc


def _tool_explain(args: dict[str, Any]) -> dict[str, Any]:
    from airlean.report import explain as explain_mod

    recording = _req_str(args, "recording")
    rec_path = Path(recording)
    if not rec_path.is_file():
        raise UsageError(f"recording not found: {recording}")
    seq = _req_int(args, "seq", min_value=0)
    finding_idx = _opt_int(args, "finding", 0, min_value=0)
    assert finding_idx is not None
    patch = _opt_bool(args, "patch", False)
    last = _opt_int(args, "last", explain_mod.TRACE, min_value=1)
    assert last is not None
    causal_slice = _opt_bool(args, "causal_slice", False)

    # explain_data uses a 1-based finding index; MCP exposes a 0-based index (default 0).
    return explain_mod.explain_data(
        rec_path,
        seq,
        finding=finding_idx + 1,
        last=last,
        patch=patch,
        causal_slice=causal_slice,
    )


def _tool_verify(args: dict[str, Any]) -> dict[str, Any]:
    from airlean.engine import verify as verify_mod

    raw_paths = args.get("paths")
    if not isinstance(raw_paths, list) or not raw_paths:
        raise UsageError("'paths' must be a non-empty list of witness certificate JSON paths")
    paths: list[str] = []
    for item in raw_paths:
        if not isinstance(item, str) or not item.strip():
            raise UsageError("each entry in 'paths' must be a non-empty string")
        paths.append(item)

    rcp = _opt_str(args, "rcp")
    if rcp is not None and not Path(rcp).is_file():
        raise UsageError(f"rcp table file not found: {rcp}")
    recording = _opt_str(args, "recording")
    if recording is not None and not Path(recording).is_file():
        raise UsageError(f"recording not found: {recording}")

    results: list[dict[str, Any]] = []
    worst = 0
    for name in paths:
        try:
            cert = json.loads(Path(name).read_text(encoding="utf-8"))
        except (OSError, ValueError) as exc:
            raise UsageError(f"cannot read certificate {name}: {exc}") from None
        if not isinstance(cert, dict) or cert.get("schema") != verify_mod.SCHEMA:
            raise UsageError(f"{name} is not an AIRLean witness certificate ({verify_mod.SCHEMA})")
        kw: dict[str, Any] = {}
        if rcp is not None:
            kw["rcp"] = rcp
        verdict, reason = verify_mod.lean_check(name, recording, **kw)
        finding = cert.get("finding") or {}
        dispatch = cert.get("dispatch") or {}
        results.append({
            "path": name,
            "verdict": verdict,
            "reason": reason,
            "kind": finding.get("kind"),
            "kernel": dispatch.get("kernel"),
            "line": finding.get("line"),
            "seq": dispatch.get("seq"),
        })
        worst = max(worst, {verify_mod.REFUTED: 2, verify_mod.UNCHECKED: 1}.get(verdict, 0))

    overall_code = (OK, UNTRUSTED, FINDINGS)[worst]
    return {
        "schema": "airlean-verify",
        "schema_version": 1,
        "exit_code": int(overall_code),
        "all_verified": all(r["verdict"] == verify_mod.VERIFIED for r in results),
        "counts": {
            "verified": sum(1 for r in results if r["verdict"] == verify_mod.VERIFIED),
            "refuted": sum(1 for r in results if r["verdict"] == verify_mod.REFUTED),
            "cannot_check": sum(1 for r in results if r["verdict"] == verify_mod.UNCHECKED),
        },
        "results": results,
    }


def _run_prove_tool(args: dict[str, Any], *, is_equiv: bool) -> dict[str, Any]:
    from airlean.checks import prove as prove_mod

    if is_equiv:
        src1_raw = _opt_str(args, "source") or _opt_str(args, "source1")
        src2_raw = _opt_str(args, "source2") or _opt_str(args, "equiv")
        if not src1_raw or not src1_raw.strip():
            raise UsageError("missing required string argument 'source' (or 'source1')")
        if not src2_raw or not src2_raw.strip():
            raise UsageError("missing required string argument 'source2' (or 'equiv')")
    else:
        src1_raw = _req_str(args, "source")
        src2_raw = None

    spec_raw = _req_str(args, "spec")
    kernel_override = _opt_str(args, "kernel")
    kernel2 = _opt_str(args, "kernel2") if is_equiv else None
    uncompared = _opt_str_list(args, "uncompared") if is_equiv else None
    only = _opt_str_list(args, "only")
    defines = _opt_str_list(args, "defines")
    samples = _opt_int(args, "samples", 16, min_value=0)
    timeout = _opt_int(args, "timeout", 60, min_value=1)
    seed = _opt_int(args, "seed", 1)
    max_unroll = _opt_int(args, "max_unroll", None, min_value=1)
    run_gpu = _opt_bool(args, "gpu", False)
    assert samples is not None and timeout is not None and seed is not None

    with contextlib.ExitStack() as stack:
        src1_path = _materialize_source_arg(stack, src1_raw, "source1")
        src2_path = _materialize_source_arg(stack, src2_raw, "source2") if src2_raw is not None else None
        spec_path = _materialize_spec_arg(stack, spec_raw, kernel_override)

        kwargs: dict[str, Any] = {
            "timeout": timeout,
            "samples": samples,
            "seed": seed,
            "defines": defines,
            "only": only,
            "max_unroll": max_unroll,
        }
        if is_equiv:
            kwargs["equiv"] = src2_path
            kwargs["kernel2"] = kernel2
            kwargs["uncompared"] = uncompared

        res = prove_mod.prove(src1_path, spec_path, **kwargs)
        doc = dict(res)
        if run_gpu and doc.get("status") == "refuted":
            doc["gpu"] = prove_mod.gpu_replay(
                src1_path,
                spec_path,
                doc,
                defines=defines,
                equiv=src2_path,
                kernel2=kernel2,
            )

    if isinstance(doc.get("counterexample"), dict):
        doc["decoded_counterexample"] = _decode_counterexample(doc["counterexample"])
    doc["exit_code"] = int(prove_mod.EXIT.get(doc.get("status"), 3))
    return doc


def _tool_prove(args: dict[str, Any]) -> dict[str, Any]:
    return _run_prove_tool(args, is_equiv=False)


def _tool_prove_equiv(args: dict[str, Any]) -> dict[str, Any]:
    return _run_prove_tool(args, is_equiv=True)


def _tool_capture_spec(args: dict[str, Any]) -> dict[str, Any]:
    from airlean.checks import refcapture

    fn_source = _req_str(args, "fn_source")
    raw_inputs = args.get("inputs")
    if not isinstance(raw_inputs, dict) or not raw_inputs:
        raise UsageError("'inputs' must be a non-empty JSON object mapping buffer names to specs")
    kernel = _req_str(args, "kernel")
    grid = args.get("grid")
    threadgroup = args.get("threadgroup")
    if grid is None:
        raise UsageError("missing required argument 'grid'")
    if threadgroup is None:
        raise UsageError("missing required argument 'threadgroup'")
    output_name = _opt_str(args, "output_name") or "out"
    output_slot = _opt_int(args, "output_slot", None, min_value=0)
    inout_raw = args.get("inout")
    if inout_raw is not None and not isinstance(inout_raw, (bool, list)):
        raise UsageError("argument 'inout' must be a boolean or list of buffer names")
    backend = _opt_str(args, "backend") or "auto"
    samples = _opt_int(args, "samples", 8, min_value=0)
    seed = _opt_int(args, "seed", 1)
    timeout = _opt_float(args, "timeout", 15.0, min_value=0.1, max_value=120.0)
    extract_requires = _opt_bool(args, "extract_requires", False)
    assert samples is not None and seed is not None

    cap = refcapture.capture_reference(
        fn_source,
        raw_inputs,
        kernel=kernel,
        grid=grid,
        threadgroup=threadgroup,
        output_name=output_name,
        output_slot=output_slot,
        inout=inout_raw,
        backend=backend,
        timeout=timeout,
        samples=samples,
        seed=seed,
    )
    out_doc: dict[str, Any] = {
        "schema": "airlean-capture-spec",
        "schema_version": 1,
        "kernel": kernel,
        "spec_text": cap.spec_text,
        "ensures": list(cap.ensures),
        "outputs": [
            {
                "name": o["name"],
                "slot": o["slot"],
                "ty": o["ty"],
                "shape": list(o["shape"]),
                "count": o["count"],
                "is_inout": bool(o.get("is_inout", False)),
            }
            for o in cap.outputs
        ],
        "inout_buffers": list(cap.inout_buffers),
        "output_ty": cap.output_ty,
        "output_shape": list(cap.output_shape),
        "output_count": cap.output_count,
        "output_slot": cap.output_slot,
        "backend_used": cap.backend_used,
        "samples_checked": cap.samples_checked,
    }
    if extract_requires:
        out_doc["proposed_requires"] = list(cap.proposed_requires)
    return out_doc


def _tool_check_report(args: dict[str, Any]) -> dict[str, Any]:
    from airlean.report import lint_report

    report_md = _req_str(args, "report_markdown")
    findings_doc = args.get("findings_doc")
    findings_path = _opt_str(args, "findings_path")
    if (findings_doc is not None) == (findings_path is not None):
        raise UsageError("provide exactly one of 'findings_doc' or 'findings_path'")

    if findings_path is not None:
        fpath = Path(findings_path)
        if not fpath.is_file():
            raise UsageError(f"findings file not found: {findings_path}")
        try:
            doc = json.loads(fpath.read_text(encoding="utf-8"))
        except (OSError, ValueError) as exc:
            raise UsageError(f"cannot read findings JSON {findings_path}: {exc}") from None
    else:
        doc = findings_doc

    if not isinstance(doc, dict):
        raise UsageError("'findings_doc' must be a JSON object")

    errors = lint_report.check_report(report_md, doc)
    gt = lint_report.extract_ground_truth(doc)
    return {
        "schema": "airlean-check-report",
        "schema_version": 1,
        "ok": len(errors) == 0,
        "error_count": len(errors),
        "errors": errors,
        "ground_truth": gt,
    }


def _tool_verify_opt(args: dict[str, Any]) -> dict[str, Any]:
    from airlean.checks import opt as opt_mod

    baseline = _req_str(args, "baseline")
    candidate = _req_str(args, "candidate")
    kernel = _req_str(args, "kernel")
    kernel2 = _opt_str(args, "kernel2")
    if "grid" not in args or "threadgroup" not in args or "buffers" not in args:
        raise UsageError("missing required argument: 'grid', 'threadgroup', and 'buffers' are required")
    grid = args["grid"]
    threadgroup = args["threadgroup"]
    buffers = args["buffers"]
    mode = _opt_str(args, "mode") or "strict"
    equiv_tier = _opt_str(args, "equiv_tier") or "bit-exact"
    spec = _opt_str(args, "spec")
    extra_raw = args.get("extra_shapes") or []
    if not isinstance(extra_raw, list):
        raise UsageError("'extra_shapes' must be a list of [grid, threadgroup] pairs")
    extra_shapes = [(pair[0], pair[1]) for pair in extra_raw]
    uncompared = _opt_str_list(args, "uncompared") or ()
    defines = _opt_str_list(args, "defines")
    defines2 = _opt_str_list(args, "defines2")
    timeout = _opt_int(args, "timeout", 60, min_value=1)
    samples = _opt_int(args, "samples", 16, min_value=0)
    seed = _opt_int(args, "seed", 1)
    max_unroll = _opt_int(args, "max_unroll", None, min_value=1)
    reject_suspect = _opt_bool(args, "reject_suspect", False)
    reject_precision_risk = _opt_bool(args, "reject_precision_risk", False)
    skip_prove = _opt_bool(args, "skip_prove", False)

    res = opt_mod.verify_opt(
        baseline,
        candidate,
        kernel=kernel,
        kernel2=kernel2,
        grid=grid,
        threadgroup=threadgroup,
        buffers=buffers,
        spec=spec,
        mode=mode,
        equiv_tier=equiv_tier,
        extra_shapes=extra_shapes,
        uncompared=uncompared,
        defines=defines,
        defines2=defines2,
        timeout=60 if timeout is None else timeout,
        samples=16 if samples is None else samples,
        seed=1 if seed is None else seed,
        max_unroll=max_unroll,
        reject_suspect=reject_suspect,
        reject_precision_risk=reject_precision_risk,
        skip_prove=skip_prove,
    )
    return res.to_dict()


_TOOL_HANDLERS = {
    "doctor": _tool_doctor,
    "kernel": _tool_kernel,
    "analyze": _tool_analyze,
    "explain": _tool_explain,
    "verify": _tool_verify,
    "prove": _tool_prove,
    "prove_equiv": _tool_prove_equiv,
    "capture_spec": _tool_capture_spec,
    "check_report": _tool_check_report,
    "verify_opt": _tool_verify_opt,
}


# --------------------------------------------------------------------------- JSON-RPC 2.0 protocol

def _result(req_id: Any, result: dict[str, Any]) -> dict[str, Any]:
    return {"jsonrpc": "2.0", "id": req_id, "result": result}


def _error(req_id: Any, code: int, message: str, data: Any = None) -> dict[str, Any]:
    err: dict[str, Any] = {"code": code, "message": message}
    if data is not None:
        err["data"] = data
    return {"jsonrpc": "2.0", "id": req_id, "error": err}


def _tool_response(req_id: Any, payload: dict[str, Any], *, is_error: bool = False) -> dict[str, Any]:
    return _result(
        req_id,
        {
            "content": [{"type": "text", "text": json.dumps(payload, indent=2, default=str)}],
            "structuredContent": payload,
            "isError": is_error,
        },
    )


def handle_message(msg: dict[str, Any]) -> dict[str, Any] | None:
    """Handle one decoded JSON-RPC 2.0 message; return a response dict or None for notifications."""
    if not isinstance(msg, dict):
        return _error(None, INVALID_REQUEST, "Invalid Request: expected JSON object")

    has_id = "id" in msg
    req_id = msg.get("id")
    if has_id and (isinstance(req_id, bool) or not isinstance(req_id, (int, str, type(None)))):
        return _error(None, INVALID_REQUEST, "Invalid Request: 'id' must be a string, integer, or null")

    if msg.get("jsonrpc") != "2.0":
        return _error(req_id if has_id else None, INVALID_REQUEST, "Invalid Request: 'jsonrpc' must be '2.0'")

    method = msg.get("method")
    if not isinstance(method, str) or not method:
        return _error(req_id if has_id else None, INVALID_REQUEST, "Invalid Request: missing or invalid 'method'")

    # JSON-RPC 2.0 notifications omit 'id' and receive no response.
    if not has_id:
        return None

    params = msg.get("params")
    if params is None:
        params = {}
    elif not isinstance(params, dict):
        return _error(req_id, INVALID_PARAMS, "Invalid params: expected JSON object")

    if method == "initialize":
        from airlean.cli.formatting import version

        client_ver = params.get("protocolVersion")
        if isinstance(client_ver, str) and client_ver in SUPPORTED_PROTOCOL_VERSIONS:
            proto_ver = client_ver
        else:
            proto_ver = PROTOCOL_VERSION
        return _result(
            req_id,
            {
                "protocolVersion": proto_ver,
                "capabilities": {"tools": {}},
                "serverInfo": {"name": "airlean", "version": version()},
            },
        )

    if method == "ping":
        return _result(req_id, {})

    if method == "tools/list":
        return _result(req_id, {"tools": TOOLS})

    if method == "tools/call":
        name = params.get("name")
        if not isinstance(name, str) or not name:
            return _error(req_id, INVALID_PARAMS, "Invalid params: 'name' must be a non-empty string")
        arguments = params.get("arguments")
        if arguments is None:
            arguments = {}
        elif not isinstance(arguments, dict):
            return _error(req_id, INVALID_PARAMS, "Invalid params: 'arguments' must be a JSON object")

        handler = _TOOL_HANDLERS.get(name)
        if handler is None:
            return _error(req_id, INVALID_PARAMS, f"Unknown tool: {name}")

        captured = io.StringIO()
        try:
            with contextlib.redirect_stdout(captured):
                payload = handler(arguments)
        except Exception as exc:  # noqa: BLE001 - never crash the stdio MCP server on tool failure
            return _tool_response(
                req_id,
                {"error": str(exc), "error_type": type(exc).__name__},
                is_error=True,
            )
        return _tool_response(req_id, payload, is_error=False)

    return _error(req_id, METHOD_NOT_FOUND, f"Method not found: {method}")


# --------------------------------------------------------------------------- stdio framing

def _read_exact_utf8(stream: Any, n_bytes: int) -> str:
    """Read exactly `n_bytes` UTF-8 bytes from a text stream without over-reading."""
    parts: list[str] = []
    rem = n_bytes
    while rem > 0:
        take = max(1, rem // 4)
        chunk = stream.read(take)
        if not chunk:
            break
        parts.append(chunk)
        rem -= len(chunk.encode("utf-8"))
    return "".join(parts)


def _write_message(out: Any, resp: dict[str, Any], *, framed: bool) -> None:
    body = json.dumps(resp, separators=(",", ":"), ensure_ascii=False, default=str)
    if framed:
        nbytes = len(body.encode("utf-8"))
        out.write(f"Content-Length: {nbytes}\r\n\r\n{body}")
    else:
        out.write(body + "\n")
    out.flush()


def _is_header_line(line: str) -> bool:
    stripped = line.strip()
    if not stripped or stripped[0] in ("{", "[", '"'):
        return False
    name, sep, _ = stripped.partition(":")
    return bool(sep) and name.replace("-", "").isalnum() and name.lower() in ("content-length", "content-type")


def serve_stdio(stdin: Any = None, stdout: Any = None) -> int:
    """Run the JSON-RPC 2.0 MCP server loop over `stdin`/`stdout` until EOF."""
    inp = sys.stdin if stdin is None else stdin
    out = sys.stdout if stdout is None else stdout

    try:
        while True:
            line = inp.readline()
            if not line:
                return 0
            if not line.strip():
                continue

            framed = _is_header_line(line)
            if framed:
                headers: dict[str, str] = {}
                cur = line
                while cur and cur.strip():
                    k, sep, v = cur.partition(":")
                    if sep:
                        headers[k.strip().lower()] = v.strip()
                    cur = inp.readline()
                raw_len = headers.get("content-length")
                if raw_len is None:
                    _write_message(
                        out,
                        _error(None, PARSE_ERROR, "Parse error: missing Content-Length header"),
                        framed=True,
                    )
                    continue
                try:
                    length = int(raw_len)
                    if length < 0:
                        raise ValueError("negative length")
                except ValueError:
                    _write_message(
                        out,
                        _error(None, PARSE_ERROR, f"Parse error: invalid Content-Length {raw_len!r}"),
                        framed=True,
                    )
                    continue
                raw = _read_exact_utf8(inp, length)
                if not raw:
                    return 0
            else:
                raw = line.strip()

            try:
                msg = json.loads(raw)
            except ValueError as exc:
                _write_message(
                    out,
                    _error(None, PARSE_ERROR, f"Parse error: {exc}"),
                    framed=framed,
                )
                continue

            resp = handle_message(msg)
            if resp is not None:
                _write_message(out, resp, framed=framed)
    except KeyboardInterrupt:
        return 0


def cmd_mcp(args: Any = None) -> int:
    """CLI entrypoint for `airlean mcp`."""
    _ = args
    return serve_stdio()
