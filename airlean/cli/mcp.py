"""Read-only Model Context Protocol (MCP) stdio server (`airlean mcp`).

Implements JSON-RPC 2.0 over stdio using Python's standard library only. Supports both standard
MCP newline-delimited JSON (NDJSON) and `Content-Length`-framed input, replying in whichever
framing each request used.

Security: strictly read/check-only. Exposes only five diagnostic/checking tools (`doctor`,
`kernel`, `analyze`, `explain`, `verify`) and never executes arbitrary shell commands or user
programs. Tool handlers execute with `sys.stdout` redirected so accidental `print()` calls in
wrapped APIs can never corrupt the JSON-RPC stdio stream.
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


_TOOL_HANDLERS = {
    "doctor": _tool_doctor,
    "kernel": _tool_kernel,
    "analyze": _tool_analyze,
    "explain": _tool_explain,
    "verify": _tool_verify,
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
