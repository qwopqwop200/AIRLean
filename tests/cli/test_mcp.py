"""Unit tests for the read-only stdlib stdio MCP server (`airlean/cli/mcp.py`). GPU-free."""
from __future__ import annotations

import io
import json
from collections import Counter
from pathlib import Path
from unittest.mock import patch

from airlean.analyze import Analysis, Coverage
from airlean.cli import mcp
from airlean.dispatch import DEFINITE, SUSPECT, Dispatch, Finding
from airlean.engine import verify as verify_mod
from airlean.errors import RunStatus, ToolError
from airlean.tools import doctor as doctor_mod


def _fake_analysis(findings: list[Finding] | None = None, launches: int = 1, full: int = 1) -> Analysis:
    return Analysis(
        findings=list(findings or ()),
        stats=Counter({"sem:ok": launches}),
        not_analysed=[],
        status=RunStatus(),
        coverage=Coverage(launches=launches, full=full),
    )


def _fake_finding(kernel: str = "diff_kernel") -> Finding:
    return Finding(
        tier=DEFINITE,
        kind="oob-read",
        kernel=kernel,
        line=42,
        src="diff.metal:10",
        message="out-of-bounds read at offset 16384 >= size 16384",
        thread=((0, 0, 0), (63, 0, 0)),
        address="buffer 0 + 16384",
        details={"source": "sem", "rule": "out-of-bounds", "offset": 16384, "size": 16384},
    )


def _frame(obj: dict) -> str:
    body = json.dumps(obj, separators=(",", ":"), ensure_ascii=False)
    nbytes = len(body.encode("utf-8"))
    return f"Content-Length: {nbytes}\r\n\r\n{body}"


def _parse_framed_stream(raw: str) -> list[dict]:
    """Parse one or more `Content-Length` framed JSON-RPC messages from a string."""
    buf = raw.encode("utf-8")
    out: list[dict] = []
    pos = 0
    while pos < len(buf):
        sep = buf.find(b"\r\n\r\n", pos)
        assert sep != -1, f"missing header terminator in {buf[pos:]!r}"
        header_block = buf[pos:sep].decode("ascii")
        headers = {}
        for hline in header_block.split("\r\n"):
            k, _, v = hline.partition(":")
            headers[k.strip().lower()] = v.strip()
        length = int(headers["content-length"])
        body_start = sep + 4
        body_end = body_start + length
        out.append(json.loads(buf[body_start:body_end].decode("utf-8")))
        pos = body_end
    return out


# --------------------------------------------------------------------------- protocol methods

def test_initialize_ping_notification_and_tools_list():
    init = mcp.handle_message({
        "jsonrpc": "2.0",
        "id": 1,
        "method": "initialize",
        "params": {"protocolVersion": "2024-11-05", "clientInfo": {"name": "test"}},
    })
    assert init is not None
    assert init["jsonrpc"] == "2.0"
    assert init["id"] == 1
    assert init["result"]["protocolVersion"] == "2024-11-05"
    assert init["result"]["capabilities"] == {"tools": {}}
    assert init["result"]["serverInfo"]["name"] == "airlean"
    assert isinstance(init["result"]["serverInfo"]["version"], str)

    # Unsupported client protocol version falls back to PROTOCOL_VERSION
    init_fallback = mcp.handle_message({
        "jsonrpc": "2.0",
        "id": "init-2",
        "method": "initialize",
        "params": {"protocolVersion": "1999-01-01"},
    })
    assert init_fallback is not None
    assert init_fallback["result"]["protocolVersion"] == mcp.PROTOCOL_VERSION

    # Notifications (no id) must return None
    assert mcp.handle_message({"jsonrpc": "2.0", "method": "notifications/initialized"}) is None
    assert mcp.handle_message({"jsonrpc": "2.0", "method": "notifications/cancelled", "params": {"requestId": 1}}) is None

    # Ping with id=0 (falsy integer ID must still get a reply!)
    pong = mcp.handle_message({"jsonrpc": "2.0", "id": 0, "method": "ping"})
    assert pong == {"jsonrpc": "2.0", "id": 0, "result": {}}

    # tools/list exposes ONLY the exact 10 read-only tools
    listed = mcp.handle_message({"jsonrpc": "2.0", "id": 2, "method": "tools/list"})
    assert listed is not None
    tools = listed["result"]["tools"]
    names = [t["name"] for t in tools]
    assert names == [
        "doctor",
        "kernel",
        "analyze",
        "explain",
        "verify",
        "prove",
        "prove_equiv",
        "capture_spec",
        "check_report",
        "verify_opt",
    ]
    forbidden = {"shell", "exec", "run", "command", "record", "check", "bash", "python"}
    assert forbidden.isdisjoint(names)
    for tool in tools:
        assert isinstance(tool["description"], str) and tool["description"]
        schema = tool["inputSchema"]
        assert schema["type"] == "object"
        assert "properties" in schema


# --------------------------------------------------------------------------- tool calls

def test_tool_doctor():
    fake_checks = [
        doctor_mod.Check(doctor_mod.OK, "Metal toolchain", "Apple metal 32023"),
        doctor_mod.Check(doctor_mod.OK, "GPU", "Apple M4 Pro, GPU family Apple9"),
        doctor_mod.Check(doctor_mod.OK, "Lean deciders", "1 of 1 built and current"),
    ]
    with (
        patch.object(doctor_mod, "collect", return_value=(fake_checks, 0)) as m_collect,
        patch.object(doctor_mod, "current_build", return_value=("Apple9", "26.2", "26B100", "Apple M4 Pro")),
    ):
        resp = mcp.handle_message({
            "jsonrpc": "2.0",
            "id": 10,
            "method": "tools/call",
            "params": {"name": "doctor", "arguments": {"probes": True}},
        })
    m_collect.assert_called_once_with(with_probes=True)
    assert resp is not None
    res = resp["result"]
    assert res["isError"] is False
    doc = res["structuredContent"]
    assert doc["schema"] == "airlean-doctor"
    assert doc["passed"] is True
    assert len(doc["checks"]) == 3
    assert json.loads(res["content"][0]["text"]) == doc


def test_tool_kernel_inline_source_and_file(tmp_path: Path):
    fake_dispatch = Dispatch(
        kernel="oob_k",
        library_kind="source",
        source="kernel void oob_k() {}",
        grid=(64, 1, 1),
        threads_per_threadgroup=(64, 1, 1),
    )
    fake_res = _fake_analysis(findings=[_fake_finding("oob_k")], launches=1, full=1)

    seen_paths: list[Path] = []

    def fake_build(fpath, kname, grid, tg, bufs):
        seen_paths.append(Path(fpath))
        assert Path(fpath).is_file()
        assert kname == "oob_k"
        assert grid == (128, 1, 1)
        assert tg == (64, 1, 1)
        assert len(bufs) == 1 and bufs[0][0] == "out"
        return fake_dispatch

    with (
        patch("airlean.checks.kernel.build_dispatch", side_effect=fake_build),
        patch("airlean.analyze.run_pipeline", return_value=fake_res) as m_pipe,
    ):
        resp = mcp.handle_message({
            "jsonrpc": "2.0",
            "id": 11,
            "method": "tools/call",
            "params": {
                "name": "kernel",
                "arguments": {
                    "source": "kernel void oob_k(device float* out [[buffer(0)]]) {}",
                    "kernel": "oob_k",
                    "grid": "128",
                    "threadgroup": [64],
                    "buffers": {"out": "64:float32"},
                    "no_gpu": True,
                    "stage": "b",
                },
            },
        })
    assert resp is not None
    res = resp["result"]
    assert res["isError"] is False
    sc = res["structuredContent"]
    assert sc["kernel"] == "oob_k"
    assert sc["exit_code"] == 1
    assert sc["summary"]["definite"] == 1
    assert sc["findings"][0]["kind"] == "oob-read"
    # Temp .metal file created for inline source must be cleaned up after the call
    assert len(seen_paths) == 1
    assert not seen_paths[0].exists()
    opts = m_pipe.call_args.args[2]
    assert opts.gpu is False and opts.sem is True

    # Also test file path mode
    metal_file = tmp_path / "k.metal"
    metal_file.write_text("kernel void oob_k() {}", encoding="utf-8")
    with (
        patch("airlean.checks.kernel.build_dispatch", side_effect=fake_build),
        patch("airlean.analyze.run_pipeline", return_value=_fake_analysis()),
    ):
        resp2 = mcp.handle_message({
            "jsonrpc": "2.0",
            "id": 12,
            "method": "tools/call",
            "params": {
                "name": "kernel",
                "arguments": {
                    "path": str(metal_file),
                    "kernel": "oob_k",
                    "grid": [128, 1, 1],
                    "threadgroup": "64",
                    "buffers": ["out=64:float32"],
                    "no_gpu": True,
                },
            },
        })
    assert resp2 is not None
    assert resp2["result"]["isError"] is False
    assert resp2["result"]["structuredContent"]["exit_code"] == 0


def test_tool_analyze(tmp_path: Path):
    rec = tmp_path / "run.jsonl"
    rec.write_text("{}\n", encoding="utf-8")
    ds = [
        Dispatch(kernel="k0", seq=0, pid=1, epoch=0),
        Dispatch(kernel="k1", seq=1, pid=1, epoch=0),
        Dispatch(kernel="k2", seq=2, pid=1, epoch=0),
    ]
    fake_res = _fake_analysis(
        findings=[Finding(tier=SUSPECT, kind="race", kernel="k1", line=12, message="possible race")],
        launches=3,
        full=1,
    )

    with (
        patch("airlean.dispatch.load_jsonl", return_value=ds),
        patch("airlean.analyze.run_pipeline", return_value=fake_res) as m_pipe,
    ):
        resp = mcp.handle_message({
            "jsonrpc": "2.0",
            "id": 13,
            "method": "tools/call",
            "params": {
                "name": "analyze",
                "arguments": {
                    "recording": str(rec),
                    "no_gpu": True,
                    "stage": "b",
                    "seq": 1,
                    "max_launches": 1,
                },
            },
        })
    assert resp is not None
    res = resp["result"]
    assert res["isError"] is False
    sc = res["structuredContent"]
    assert sc["recording"] == str(rec)
    assert sc["summary"]["suspect"] == 1
    assert sc["coverage"]["launches"] == 3
    opts = m_pipe.call_args.args[2]
    assert opts.gpu is False and opts.sem is True and opts.hazard is False
    assert opts.only == {(1, 0, 1)}


def test_tool_explain(tmp_path: Path):
    rec = tmp_path / "run.jsonl"
    rec.write_text("{}\n", encoding="utf-8")
    fake_doc = {
        "schema": "airlean-explain",
        "schema_version": 1,
        "recording": str(rec),
        "seq": 3,
        "kernel": "diff",
        "finding": {"kind": "oob-read", "tier": "definite", "line": 42},
        "hit": True,
        "steps": [{"line": 41, "instruction": "%i = add i32 %tid, 1", "value": "64", "src": None}],
        "advisory_patch": {"summary": "guard AIR line 42", "diff": ["- load", "+ icmp"], "verified_by_stage_b": True},
    }
    with patch("airlean.report.explain.explain_data", return_value=fake_doc) as m_exp:
        resp = mcp.handle_message({
            "jsonrpc": "2.0",
            "id": 14,
            "method": "tools/call",
            "params": {
                "name": "explain",
                "arguments": {
                    "recording": str(rec),
                    "seq": 3,
                    "finding": 0,
                    "patch": True,
                },
            },
        })
    # 0-based finding=0 in MCP must translate to 1-based finding=1 in explain_data
    m_exp.assert_called_once_with(rec, 3, finding=1, last=30, patch=True, causal_slice=False)
    assert resp is not None
    assert resp["result"]["isError"] is False
    assert resp["result"]["structuredContent"] == fake_doc


def test_tool_verify(tmp_path: Path):
    cert1 = tmp_path / "c1.json"
    cert2 = tmp_path / "c2.json"
    rcp = tmp_path / "rcp.bin"
    rcp.write_bytes(b"\x00" * 16)
    cert1.write_text(json.dumps({
        "schema": verify_mod.SCHEMA,
        "schema_version": 2,
        "dispatch": {"kernel": "k1", "seq": 0},
        "finding": {"kind": "oob-read", "line": 10},
    }), encoding="utf-8")
    cert2.write_text(json.dumps({
        "schema": verify_mod.SCHEMA,
        "schema_version": 2,
        "dispatch": {"kernel": "k2", "seq": 1},
        "finding": {"kind": "race", "line": 22},
    }), encoding="utf-8")

    with patch.object(
        verify_mod,
        "lean_check",
        side_effect=[(verify_mod.VERIFIED, "confirmed in Lean"), (verify_mod.REFUTED, "mismatch")],
    ) as m_check:
        resp = mcp.handle_message({
            "jsonrpc": "2.0",
            "id": 15,
            "method": "tools/call",
            "params": {
                "name": "verify",
                "arguments": {"paths": [str(cert1), str(cert2)], "rcp": str(rcp)},
            },
        })
    assert m_check.call_count == 2
    assert m_check.call_args_list[0].kwargs == {"rcp": str(rcp)}
    assert resp is not None
    res = resp["result"]
    assert res["isError"] is False
    sc = res["structuredContent"]
    assert sc["schema"] == "airlean-verify"
    assert sc["all_verified"] is False
    assert sc["exit_code"] == 1
    assert sc["counts"] == {"verified": 1, "refuted": 1, "cannot_check": 0}
    assert [r["verdict"] for r in sc["results"]] == [verify_mod.VERIFIED, verify_mod.REFUTED]


# --------------------------------------------------------------------------- error handling & stdout isolation

def test_error_handling_and_stdout_isolation():
    # Unknown method -> -32601
    r_meth = mcp.handle_message({"jsonrpc": "2.0", "id": 1, "method": "resources/list"})
    assert r_meth is not None
    assert r_meth["error"]["code"] == -32601

    # Invalid request (wrong jsonrpc version) -> -32600
    r_req = mcp.handle_message({"jsonrpc": "1.0", "id": 2, "method": "ping"})
    assert r_req is not None
    assert r_req["error"]["code"] == -32600

    # Unknown tool -> -32602
    r_unk = mcp.handle_message({
        "jsonrpc": "2.0",
        "id": 3,
        "method": "tools/call",
        "params": {"name": "shell", "arguments": {"cmd": "id"}},
    })
    assert r_unk is not None
    assert r_unk["error"]["code"] == -32602

    # Missing required args -> structured isError=True
    r_missing = mcp.handle_message({
        "jsonrpc": "2.0",
        "id": 4,
        "method": "tools/call",
        "params": {"name": "analyze", "arguments": {}},
    })
    assert r_missing is not None
    assert r_missing["result"]["isError"] is True
    assert "recording" in r_missing["result"]["structuredContent"]["error"]

    # Exception inside tool handler -> caught, returns isError=True (never crashes)
    with patch.object(doctor_mod, "collect", side_effect=ToolError("airlean-bin is stale")):
        r_exc = mcp.handle_message({
            "jsonrpc": "2.0",
            "id": 5,
            "method": "tools/call",
            "params": {"name": "doctor", "arguments": {}},
        })
    assert r_exc is not None
    assert r_exc["result"]["isError"] is True
    assert r_exc["result"]["structuredContent"]["error"] == "airlean-bin is stale"
    assert r_exc["result"]["structuredContent"]["error_type"] == "ToolError"


def test_stdio_ndjson_roundtrip_and_stdout_protection():
    """Verify NDJSON roundtrip, blank-line skipping, invalid JSON (-32700), and stdout isolation."""
    def noisy_collect(with_probes: bool = False):
        print("NOISY DEBUG PRINT THAT MUST NOT POLLUTE STDOUT")
        return [doctor_mod.Check(doctor_mod.OK, "GPU", "Apple M4 Pro")], 0

    lines = [
        "",
        json.dumps({"jsonrpc": "2.0", "id": 1, "method": "initialize", "params": {"protocolVersion": "2024-11-05"}}),
        json.dumps({"jsonrpc": "2.0", "method": "notifications/initialized"}),
        "not valid json {{{",
        json.dumps({"jsonrpc": "2.0", "id": 2, "method": "tools/call", "params": {"name": "doctor", "arguments": {}}}),
        "   ",
        json.dumps({"jsonrpc": "2.0", "id": 3, "method": "ping"}),
    ]
    inp = io.StringIO("\n".join(lines) + "\n")
    out = io.StringIO()

    with (
        patch.object(doctor_mod, "collect", side_effect=noisy_collect),
        patch.object(doctor_mod, "current_build", return_value=("Apple9", "26.2", "26B100", "Apple M4 Pro")),
    ):
        rc = mcp.serve_stdio(inp, out)

    assert rc == 0
    raw_lines = [ln for ln in out.getvalue().splitlines() if ln.strip()]
    assert len(raw_lines) == 4  # initialize, parse error, doctor, ping (no notification reply)
    msgs = [json.loads(ln) for ln in raw_lines]
    assert "NOISY DEBUG PRINT" not in out.getvalue()
    assert msgs[0]["id"] == 1 and msgs[0]["result"]["serverInfo"]["name"] == "airlean"
    assert msgs[1]["id"] is None and msgs[1]["error"]["code"] == -32700
    assert msgs[2]["id"] == 2 and msgs[2]["result"]["isError"] is False
    assert msgs[2]["result"]["structuredContent"]["passed"] is True
    assert msgs[3] == {"jsonrpc": "2.0", "id": 3, "result": {}}


def test_stdio_content_length_framing_roundtrip():
    """Verify Content-Length framed requests (including multibyte UTF-8) receive matching framed replies."""
    req_init = {"jsonrpc": "2.0", "id": 1, "method": "initialize", "params": {"protocolVersion": "2024-11-05"}}
    req_notif = {"jsonrpc": "2.0", "method": "notifications/initialized"}
    # Include multibyte UTF-8 characters to exercise exact byte-length reading
    req_bad = {"jsonrpc": "2.0", "id": "utf8-é-🚀", "method": "no_such_method"}
    req_ping = {"jsonrpc": "2.0", "id": 2, "method": "ping"}

    stream_in = io.StringIO(_frame(req_init) + _frame(req_notif) + _frame(req_bad) + _frame(req_ping))
    stream_out = io.StringIO()

    rc = mcp.serve_stdio(stream_in, stream_out)
    assert rc == 0

    replies = _parse_framed_stream(stream_out.getvalue())
    assert len(replies) == 3
    assert replies[0]["id"] == 1 and replies[0]["result"]["capabilities"] == {"tools": {}}
    assert replies[1]["id"] == "utf8-é-🚀" and replies[1]["error"]["code"] == -32601
    assert replies[2] == {"jsonrpc": "2.0", "id": 2, "result": {}}
