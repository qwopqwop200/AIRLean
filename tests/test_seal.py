"""Verdict seal log (AIRLEAN_SEAL_LOG, lean/AIRLean/Verdict/Seal.lean, airlean/seal.py).

Every Lean decider appends a decision record to AIRLEAN_SEAL_LOG whenever it emits a
CONFIRMED or DEFINITE verdict. At the end of analyze.run_pipeline, verdictcheck
(`verify_seals`) reads that log and rejects any CONFIRMED/DEFINITE finding not backed by a
matching record from its authorized Lean decider (ToolError, CLI exit 4). GPU-free.
"""
from __future__ import annotations

import json
from pathlib import Path

import pytest

from airlean import analyze, apicheck, cli, seal, verdict
from airlean.dispatch import BufferBinding, CONFIRMED, DEFINITE, SUSPECT, Dispatch, Finding
from airlean.errors import TOOL, ToolError
from airlean.hazard import lean as hlean
from airlean.hazard.trace import Op, Trace
from forged import fault


def _minimal_dispatch(kernel: str = "k") -> Dispatch:
    return Dispatch(
        kernel=kernel,
        library_kind="source",
        source=f"kernel void {kernel}(device int *a [[buffer(0)]], uint i [[thread_position_in_grid]]) {{ a[i] = 1; }}",
        grid=(1, 1, 1),
        threads_per_threadgroup=(1, 1, 1),
        buffers=[BufferBinding(index=0, length=4, data=b"\x00" * 4)],
    )


def test_forged_definite_in_run_pipeline_raises_tool_error(monkeypatch):
    """A forged DEFINITE finding (even carrying forged details.lean='verified: ...') fails
    verdict seal verification with ToolError."""
    d = _minimal_dispatch("forged_k")
    forged_finding = fault("oob-read", DEFINITE, "forged_k", "forged out-of-bounds", line=12)
    monkeypatch.setattr(
        analyze, "analyze_dispatches",
        lambda ds, **kw: analyze.Analysis(findings=[forged_finding]),
    )
    with pytest.raises(ToolError, match="unsealed"):
        analyze.run_pipeline([d], opts=analyze.Options(gpu=False, sem=True, hazard=False))


def test_forged_definite_cli_exits_4(monkeypatch, tmp_path):
    """Injecting an unsealed DEFINITE finding into `airlean analyze` exits 4 (EXIT.TOOL)."""
    d = _minimal_dispatch("forged_cli_k")
    rec = tmp_path / "rec.jsonl"
    rec.write_text(d.to_json() + "\n")
    forged_finding = fault("oob-write", DEFINITE, "forged_cli_k", "forged oob write", line=7)
    monkeypatch.setattr(
        analyze, "analyze_dispatches",
        lambda ds, **kw: analyze.Analysis(findings=[forged_finding]),
    )
    rc = cli.main(["analyze", str(rec), "--no-gpu", "--no-hazard"])
    assert rc == TOOL


def test_verify_seals_rejects_tampering(tmp_path):
    """verdictcheck `verify_seals` enforces decider, source, kind, tier monotonicity, kernel and line."""
    log = tmp_path / "seals.jsonl"
    log.write_text("")

    def check(findings):
        return verdict.decide("seal test", {
            "op": "verify_seals",
            "seal_log": str(log),
            "findings": [seal._claim(f) for f in findings],
        })

    # SUSPECT needs no seal
    susp = Finding("oob-read", SUSPECT, "k", "maybe", line=5)
    assert check([susp])["ok"] is True

    # Empty log rejects DEFINITE
    f_def = fault("oob-read", DEFINITE, "k", "oob", line=5)
    assert check([f_def])["ok"] is False

    # Wrong decider rejected (verdictcheck cannot seal a stage-B replayed OOB)
    log.write_text(json.dumps({
        "decider": "verdictcheck", "source": "sem", "kind": "oob-read",
        "tier": DEFINITE, "kernel": "k", "line": 5,
    }) + "\n")
    assert check([f_def])["ok"] is False

    # Correct airlean-check seal passes exact match
    log.write_text(json.dumps({
        "decider": "airlean-check", "source": "sem", "kind": "oob-read",
        "tier": DEFINITE, "kernel": "k", "line": 5,
    }) + "\n")
    assert check([f_def])["ok"] is True

    # Tampered kernel, line, kind, or escalated tier (DEFINITE -> CONFIRMED) all fail
    assert check([fault("oob-read", DEFINITE, "other_k", "oob", line=5)])["ok"] is False
    assert check([fault("oob-read", DEFINITE, "k", "oob", line=6)])["ok"] is False
    assert check([fault("oob-write", DEFINITE, "k", "oob", line=5)])["ok"] is False
    assert check([fault("oob-read", CONFIRMED, "k", "oob", line=5)])["ok"] is False

    # CONFIRMED seal satisfies DEFINITE (preview gate demotion via promoted_from)
    log.write_text(json.dumps({
        "decider": "airlean-check", "source": "sem", "kind": "oob-read",
        "tier": CONFIRMED, "kernel": "k", "line": 5,
    }) + "\n")
    assert check([f_def])["ok"] is True

    # Unknown source fails closed even if a record exists
    unknown = Finding("oob-read", DEFINITE, "k", "x", details={"source": "custom-untrusted"})
    log.write_text(json.dumps({
        "decider": "verdictcheck", "source": "custom-untrusted", "kind": "oob-read",
        "tier": DEFINITE, "kernel": "k", "line": None,
    }) + "\n")
    assert check([unknown])["ok"] is False


def test_real_launch_limit_passes_sealing():
    """A real grid-axis-wrap DEFINITE decided by verdictcheck is sealed and passes run_pipeline."""
    d = Dispatch(
        kernel="huge_grid",
        library_kind="source",
        source="kernel void huge_grid(device int *a [[buffer(0)]]) {}",
        dispatch_kind="threads",
        grid=(2**32 + 64, 1, 1),
        threads_per_threadgroup=(64, 1, 1),
        buffers=[BufferBinding(index=0, length=4, data=b"\x00" * 4)],
    )
    res = analyze.run_pipeline([d], opts=analyze.Options(gpu=False, sem=True, hazard=False))
    defs = [f for f in res.findings if f.tier == DEFINITE and f.kind == "launch-limit"]
    assert len(defs) == 1


def test_real_stageb_oob_passes_sealing():
    """A real stage-B DEFINITE OOB replayed by airlean-check is sealed and passes run_pipeline."""
    d = Dispatch(
        kernel="oob_k",
        library_kind="source",
        source=(
            "#include <metal_stdlib>\nusing namespace metal;\n"
            "kernel void oob_k(device int *a [[buffer(0)]], uint i [[thread_position_in_grid]]) {\n"
            "    a[i + 4] = 1;\n"
            "}\n"
        ),
        grid=(1, 1, 1),
        threads_per_threadgroup=(1, 1, 1),
        buffers=[BufferBinding(index=0, length=4, data=b"\x00" * 4)],
    )
    res = analyze.run_pipeline([d], opts=analyze.Options(gpu=False, sem=True, hazard=False))
    defs = [f for f in res.findings if f.tier == DEFINITE and f.kind == "oob-write"]
    assert len(defs) == 1


def test_real_apicheck_and_hazardcheck_seal_records():
    """apicheck and hazardcheck write matching seal records that verify_seals accepts."""
    with seal.session() as log:
        t = Trace(pid=1, epoch=0)
        msg = "Compute Function(bad_k): missing Buffer binding at index 1 for buf."
        api_fs = apicheck.check_validation(t, {"validation": [msg]})
        assert len(api_fs) == 1 and api_fs[0].tier == DEFINITE

        t2 = Trace(
            pid=1, epoch=0,
            cbs={1: {"q": 1, "status": 5, "code": 3, "domain": "MTLCommandBufferErrorDomain",
                     "commit": 5, "complete": 10, "error": "PageFault"},
                 2: {"q": 1, "status": 4, "commit": 15, "complete": 20}},
            encs={1: {"cb": 1, "n": 1, "kind": "compute", "concurrent": False, "barriers": []},
                  2: {"cb": 2, "n": 11, "kind": "compute", "concurrent": False, "barriers": []}},
            ops=[Op(pid=1, n=2, enc=1, cb=1, kind="dispatch", seq=0, bufs={10: "b0"}),
                 Op(pid=1, n=12, enc=2, cb=2, kind="dispatch", seq=1, bufs={10: "b0"})],
        )
        from airlean.hazard.gpu_error import check_gpu_errors
        hz_fs = hlean.decide(t2, {}, check_gpu_errors(t2, {}), [])
        assert len(hz_fs) == 1 and hz_fs[0].tier == CONFIRMED

        seal.verify_seals(api_fs + hz_fs, log)
        lines = [json.loads(x) for x in Path(log).read_text().splitlines() if x.strip()]
        deciders = {r["decider"] for r in lines}
        assert {"apicheck", "hazardcheck"} <= deciders
