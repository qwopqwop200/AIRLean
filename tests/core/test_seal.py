"""Verdict seal log (AIRLEAN_SEAL_LOG, lean/AIRLean/Verdict/Seal.lean, airlean/lean/seal.py).

Every Lean decider appends a decision record to AIRLEAN_SEAL_LOG whenever it emits a
CONFIRMED or DEFINITE verdict. At the end of analyze.run_pipeline, verdictcheck
(`verify_seals`) reads that log and rejects any CONFIRMED/DEFINITE finding not backed by a
matching record from its authorized Lean decider (ToolError, CLI exit 4). GPU-free.
"""
from __future__ import annotations

import json
from pathlib import Path

import pytest
from forged import fault

from airlean import analyze, cli
from airlean.dispatch import CONFIRMED, DEFINITE, SUSPECT, BufferBinding, Dispatch, Finding
from airlean.errors import TOOL, ToolError
from airlean.hazard import apicheck
from airlean.hazard import lean as hlean
from airlean.hazard.trace import Op, Trace
from airlean.lean import seal, verdict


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
        "tier": DEFINITE, "kernel": "k", "line": 5, "rule": "out-of-bounds",
    }) + "\n")
    assert check([f_def])["ok"] is True

    # Missing or mismatched rule on airlean-check seal fails closed
    log.write_text(json.dumps({
        "decider": "airlean-check", "source": "sem", "kind": "oob-read",
        "tier": DEFINITE, "kernel": "k", "line": 5,
    }) + "\n")
    assert check([f_def])["ok"] is False
    log.write_text(json.dumps({
        "decider": "airlean-check", "source": "sem", "kind": "oob-read",
        "tier": DEFINITE, "kernel": "k", "line": 5, "rule": "dead-object",
    }) + "\n")
    assert check([f_def])["ok"] is False

    # Tampered kernel, line, kind, or escalated tier (DEFINITE -> CONFIRMED) all fail
    log.write_text(json.dumps({
        "decider": "airlean-check", "source": "sem", "kind": "oob-read",
        "tier": DEFINITE, "kernel": "k", "line": 5, "rule": "out-of-bounds",
    }) + "\n")
    assert check([fault("oob-read", DEFINITE, "other_k", "oob", line=5)])["ok"] is False
    assert check([fault("oob-read", DEFINITE, "k", "oob", line=6)])["ok"] is False
    assert check([fault("oob-write", DEFINITE, "k", "oob", line=5)])["ok"] is False
    assert check([fault("oob-read", CONFIRMED, "k", "oob", line=5)])["ok"] is False

    # CONFIRMED seal satisfies DEFINITE (preview gate demotion via promoted_from)
    log.write_text(json.dumps({
        "decider": "airlean-check", "source": "sem", "kind": "oob-read",
        "tier": CONFIRMED, "kernel": "k", "line": 5, "rule": "out-of-bounds",
    }) + "\n")
    assert check([f_def])["ok"] is True

    # Unknown source fails closed even if a record exists
    unknown = Finding("oob-read", DEFINITE, "k", "x", details={"source": "custom-untrusted"})
    log.write_text(json.dumps({
        "decider": "verdictcheck", "source": "custom-untrusted", "kind": "oob-read",
        "tier": DEFINITE, "kernel": "k", "line": None,
    }) + "\n")
    assert check([unknown])["ok"] is False


@pytest.mark.toolchain
def test_real_launch_limit_passes_sealing(monkeypatch):
    """A real grid-axis-wrap DEFINITE decided by verdictcheck is sealed and passes run_pipeline."""
    from airlean.tools import doctor
    monkeypatch.setattr(doctor, "current_build", lambda: next(iter(doctor.TESTED)))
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


@pytest.mark.toolchain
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


@pytest.mark.toolchain
def test_c2_aircheck_never_seals_confirmed_and_apicheck_binds_validation_kernel(tmp_path):
    """C2:
    1. airlean-check always seals DEFINITE even if certificate JSON claims tier='confirmed'.
    2. apicheck validation seals bind the concrete kernel name from Compute Function(k).
    3. verdictcheck observed (e.g. ggml-exact) and fuzzcheck emit valid seal records.
    """
    import os
    import subprocess

    from airlean.lean import exe as leanexe

    # 1. apicheck validation binds concrete kernel "bad_k" (rejects forged "other_k")
    with seal.session() as log:
        t = Trace(pid=1, epoch=0)
        msg = "Compute Function(bad_k): missing Buffer binding at index 1 for buf."
        api_fs = apicheck.check_validation(t, {"validation": [msg]})
        assert len(api_fs) == 1
        recs = [json.loads(x) for x in Path(log).read_text().splitlines() if x.strip()]
        assert any(r["decider"] == "apicheck" and r["kernel"] == "bad_k" for r in recs), recs
        forged_other = Finding("gpu-validation", DEFINITE, "other_k", "forged", details={"source": "api-validation"})
        with pytest.raises(ToolError, match="unsealed"):
            seal.verify_seals([forged_other], log)

    # 2. verdictcheck op="observed" seals ggml-exact and fuzzcheck seals confirmed numeric
    with seal.session() as log:
        ans = verdict.ask([{
            "op": "observed", "path": "ggml-exact", "kernel": "ggml_k",
            "exact_op": True, "exact_fill": True, "cpu_consistent": True,
            "exact_diff": 1, "reps": 3, "fresh": "REPRODUCED",
        }])[0]
        assert ans["confirmed"] is True
        obs_f = Finding(
            "ggml-exact", CONFIRMED, "ggml_k", "exact diff",
            details={"source": "observed", "observed": "ggml-exact"},
        )
        seal.verify_seals([obs_f], log)

    # 3. airlean-check certificate whose finding JSON tampers tier='confirmed' still seals DEFINITE
    d = Dispatch(
        kernel="oob_c2",
        library_kind="source",
        source=(
            "#include <metal_stdlib>\nusing namespace metal;\n"
            "kernel void oob_c2(device int *a [[buffer(0)]], uint i [[thread_position_in_grid]]) {\n"
            "    a[i + 4] = 1;\n"
            "}\n"
        ),
        grid=(1, 1, 1),
        threads_per_threadgroup=(1, 1, 1),
        buffers=[BufferBinding(index=0, length=4, data=b"\x00" * 4)],
    )
    rec = tmp_path / "c2.jsonl"
    rec.write_text(d.to_json() + "\n")
    res = analyze.run_pipeline([d], rec=rec, opts=analyze.Options(gpu=False, sem=True, hazard=False, witness=True))
    assert res.certificates, res.findings
    _f, cert_doc = res.certificates[0]
    cert_doc = json.loads(json.dumps(cert_doc))
    cert_doc["finding"]["tier"] = CONFIRMED  # attempt seal forgery via untrusted JSON tier!
    tampered = tmp_path / "tampered.cert.json"
    tampered.write_text(json.dumps(cert_doc))
    seal_log = tmp_path / "c2_seal.jsonl"
    env = {**os.environ, "AIRLEAN_SEAL_LOG": str(seal_log)}
    exe = leanexe.require("airlean-check", "c2 test")
    r = subprocess.run([str(exe), str(tampered), "--recording", str(rec)], capture_output=True, text=True, env=env, timeout=120)
    assert r.returncode == 0, r.stdout + r.stderr
    recs = [json.loads(x) for x in seal_log.read_text().splitlines() if x.strip()]
    assert recs and all(rec_item["tier"] == DEFINITE for rec_item in recs), recs


def test_seal_hardening_one_to_one_triage_fill_and_env_binding(tmp_path):
    """Seal hardening (#17, #18):
    1. A single seal record cannot cover two strong findings (1-to-1 consumption).
    2. Empty kernel on a kernel-bound source (`sem`) does not act as a wildcard.
    3. `--triage` (`observed='gpu-validation'`) and `neighbour-fill` (`observed='neighbour-fill'`)
       CONFIRMED promotions pass seal verification instead of aborting with exit 4.
    4. Inside `seal.session()`, `verify_seals` reads `AIRLEAN_SEAL_LOG` from the environment
       even if the JSON request tries to point `seal_log` at a forged file.
    """
    log = tmp_path / "seals.jsonl"

    def check(findings, log_path=log):
        return verdict.decide("seal hardening", {
            "op": "verify_seals",
            "seal_log": str(log_path),
            "findings": [seal._claim(f) for f in findings],
        })

    f1 = fault("oob-read", DEFINITE, "k", "oob", line=5)
    f2 = fault("oob-read", DEFINITE, "k", "oob 2", line=5)

    # 1. One seal record covers one finding, NOT two
    log.write_text(json.dumps({
        "decider": "airlean-check", "source": "sem", "kind": "oob-read",
        "tier": DEFINITE, "kernel": "k", "line": 5, "rule": "out-of-bounds",
    }) + "\n")
    assert check([f1])["ok"] is True
    assert check([f1, f2])["ok"] is False

    # 2. Empty kernel or missing line does not wildcard-match a kernel-bound `airlean-check` claim
    log.write_text(json.dumps({
        "decider": "airlean-check", "source": "sem", "kind": "oob-read",
        "tier": DEFINITE, "kernel": "", "line": 5, "rule": "out-of-bounds",
    }) + "\n")
    assert check([f1])["ok"] is False
    log.write_text(json.dumps({
        "decider": "airlean-check", "source": "sem", "kind": "oob-read",
        "tier": DEFINITE, "kernel": "k", "line": None, "rule": "out-of-bounds",
    }) + "\n")
    assert check([f1])["ok"] is False

    # 2b. Missing line on symb/lint seals also fails closed
    symb_f = Finding("oob-read", DEFINITE, "k", "symb", line=9, details={"source": "symb"})
    log.write_text(json.dumps({
        "decider": "leaneval", "source": "symb", "kind": "oob-read",
        "tier": DEFINITE, "kernel": "k", "line": None,
    }) + "\n")
    assert check([symb_f])["ok"] is False
    lint_f = Finding("float-cas-compare", DEFINITE, "k", "lint", line=4, details={"source": "lint"})
    log.write_text(json.dumps({
        "decider": "verdictcheck", "source": "lint", "kind": "float-cas-compare",
        "tier": DEFINITE, "kernel": "k", "line": None,
    }) + "\n")
    assert check([lint_f])["ok"] is False

    # 3. Triage and neighbour-fill CONFIRMED promotions require matching `observed`, `line`, and `rule`
    log.write_text(
        json.dumps({"decider": "verdictcheck", "source": "triage", "kind": "oob-read",
                    "tier": CONFIRMED, "kernel": "k", "line": 5, "rule": "out-of-bounds",
                    "observed": "gpu-validation"}) + "\n"
        + json.dumps({"decider": "verdictcheck", "source": "triage", "kind": "oob-write",
                      "tier": CONFIRMED, "kernel": "k", "line": 8, "rule": "out-of-bounds",
                      "observed": "neighbour-fill"}) + "\n"
    )
    triaged = Finding(
        "oob-read", CONFIRMED, "k", "triaged", line=5, thread=((0, 0, 0), (0, 0, 0)),
        details={"source": "sem", "rule": "out-of-bounds", "observed": "gpu-validation"},
    )
    filled = Finding(
        "oob-write", CONFIRMED, "k", "filled", line=8, thread=((0, 0, 0), (0, 0, 0)),
        details={"source": "sem", "rule": "out-of-bounds", "observed": "neighbour-fill"},
    )
    assert check([triaged, filled])["ok"] is True

    # Missing line or mismatched rule on triage/fill seal fails closed (BUG160)
    log.write_text(json.dumps({
        "decider": "verdictcheck", "source": "triage", "kind": "oob-read",
        "tier": CONFIRMED, "kernel": "k", "line": None, "rule": "out-of-bounds",
        "observed": "gpu-validation",
    }) + "\n")
    assert check([triaged])["ok"] is False
    log.write_text(json.dumps({
        "decider": "verdictcheck", "source": "triage", "kind": "oob-read",
        "tier": CONFIRMED, "kernel": "k", "line": 5, "rule": "constant-write",
        "observed": "gpu-validation",
    }) + "\n")
    assert check([triaged])["ok"] is False

    # Cross-matching triage vs neighbour-fill or omitting observed fails closed
    log.write_text(json.dumps({
        "decider": "verdictcheck", "source": "triage", "kind": "oob-read",
        "tier": CONFIRMED, "kernel": "k", "line": 5, "rule": "out-of-bounds",
        "observed": "neighbour-fill",
    }) + "\n")
    assert check([triaged])["ok"] is False
    log.write_text(json.dumps({
        "decider": "verdictcheck", "source": "triage", "kind": "oob-read",
        "tier": CONFIRMED, "kernel": "k", "line": 5, "rule": "out-of-bounds",
    }) + "\n")
    assert check([triaged])["ok"] is False

    # 4. Inside seal.session(), AIRLEAN_SEAL_LOG overrides a forged request `seal_log`
    forged_log = tmp_path / "forged.jsonl"
    forged_log.write_text(json.dumps({
        "decider": "airlean-check", "source": "sem", "kind": "oob-read",
        "tier": DEFINITE, "kernel": "k", "line": 5, "rule": "out-of-bounds",
    }) + "\n")
    with seal.session():
        assert check([f1], log_path=forged_log)["ok"] is False


def test_non_pipeline_dict_seal_and_hw_gate(tmp_path, monkeypatch):
    """Non-pipeline dict helpers enforce both Lean verdict sealing and hardware build gating."""
    from airlean.engine import findings as FD
    from airlean.gpu import mathtab
    from airlean.lean import monitor as monitorlean

    # 1. Unsealed CONFIRMED dict record raises ToolError
    log = tmp_path / "empty.jsonl"
    log.write_text("")
    with pytest.raises(ToolError, match="unsealed"):
        seal.verify_dict_records(
            [{"tier": "CONFIRMED", "kind": "large-stride"}],
            log,
            source="large-stride",
            kind_fn=lambda _r: "large-stride",
        )

    # 2. cap_untested_dict caps measured dict records on untested hardware and leaves full tested builds untouched
    from airlean.hw import registry
    full_build = next(p.build_key for p in registry.load_profiles() if p.is_full)
    rec = {"tier": "CONFIRMED", "confirmed": True, "reason": "measured"}
    FD.cap_untested_dict(rec, source="ggml", measured=True, build=full_build)
    assert rec["tier"] == "CONFIRMED" and rec["confirmed"] is True

    FD.cap_untested_dict(rec, source="ggml", measured=True, build=("Apple7", "15.0", "24A335", "Apple M1"))
    assert rec["tier"] == "SUSPECT" and rec["confirmed"] is False
    assert rec["details"]["untested_hardware"] is True

    # 3. Foreign recording build disables host-measured math/rcp tables
    rec_path = tmp_path / "foreign.jsonl"
    rec_path.write_text("")
    (tmp_path / "foreign.jsonl.meta.jsonl").write_text(
        json.dumps({"phase": "start", "env": {"gpu": "Apple M1", "gpu_family": "Apple7",
                                              "macos": "15.0", "macos_build": "24A335"}}) + "\n"
    )
    assert analyze._foreign_recording_build(rec_path) is True
    monkeypatch.setenv("AIRLEAN_NO_HOST_TABLES", "1")
    assert mathtab.table_file(measure_missing=False) is None
    assert monitorlean.rcp_file() is None


def test_fuzz_finalize_record_seals_and_gates_hardware(tmp_path, monkeypatch):
    """Fuzz runner/exhaustive/call_order/metamorphic/boundary findings go through hwGate + Lean seal."""
    from airlean.fuzz import runner
    from airlean.lean import observed
    from airlean.tools import doctor

    # 1. On a tested build, a verdictcheck-confirmed fuzz record passes finalize_fuzz_record
    monkeypatch.setattr(doctor, "current_build", lambda: next(iter(doctor.TESTED)))
    with seal.session() as seal_log:
        ok, _ = observed.decide("fuzz", {
            "kind": "value", "dtype": "float32", "tie_documented": False,
            "reps": 3, "cpu": "pass", "cpu32": None, "exact_ref": False,
            "half_acc": False, "fresh": "REPRODUCED", "lean": [["confirmed", "within"]],
        })
        assert ok is True
        rec = {"tier": "confirmed", "op": "sum"}
        runner.finalize_fuzz_record(rec, seal_log, source="fuzz")
        assert rec["tier"] == "confirmed"

    # 2. On an untested build, finalize_fuzz_record caps `fuzz` to SUSPECT before seal check
    monkeypatch.setattr(doctor, "current_build", lambda: ("Apple7", "15.0", "24A335", "Apple M1"))
    with seal.session() as seal_log:
        rec = {"tier": "confirmed", "op": "sum"}
        runner.finalize_fuzz_record(rec, seal_log, source="fuzz")
        assert rec["tier"] == "suspect"
        assert rec["details"]["untested_hardware"] is True

    # 3. A forged CONFIRMED fuzz record with no verdictcheck seal fails with ToolError (exit 4)
    monkeypatch.setattr(doctor, "current_build", lambda: next(iter(doctor.TESTED)))
    with seal.session() as seal_log:
        with pytest.raises(ToolError, match="unsealed"):
            runner.finalize_fuzz_record({"tier": "confirmed", "op": "sum"}, seal_log, source="fuzz")


def test_apicheck_command_buffer_validation_seal_verifies():
    """LBUG042: command-buffer-level api-validation messages seal '<command buffer>' and verify."""
    with seal.session() as log:
        t = Trace(pid=1, epoch=0)
        msg = "The following Metal object is being destroyed while still required to be alive by the command buffer 0x1"
        api_fs = apicheck.check_validation(t, {"validation": [msg]})
        assert len(api_fs) == 1
        assert api_fs[0].kernel == "<command buffer>"
        assert api_fs[0].tier == DEFINITE
        seal.verify_seals(api_fs, log)



