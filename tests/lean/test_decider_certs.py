"""End-to-end verification tests for all-decider certificates and details.trust."""
from __future__ import annotations

import json
from pathlib import Path

from airlean import cli
from airlean.dispatch import CONFIRMED, DEFINITE, Finding
from airlean.engine import findings
from airlean.engine.verify import REFUTED, UNCHECKED, VERIFIED, decider_certificate, lean_check


def _check(tmp_path: Path, name: str, cert: dict):
    p = tmp_path / f"{name}.json"
    p.write_text(json.dumps(cert))
    return p, lean_check(p)


def test_guard_tiers_attaches_details_trust():
    f = Finding(
        kind="launch-limit",
        tier=DEFINITE,
        kernel="big_grid",
        line=None,
        message="grid axis exceeds 2^32-1",
        details={
            "source": "launch",
            "rule": "grid-axis-wrap",
            "kind": "threadgroups",
            "grid": [(1 << 26) + 3, 1, 1],
            "tpt": [64, 1, 1],
            "threadgroups_launched": (1 << 26) + 3,
            "threadgroups_executed": 3,
        },
    )
    out = findings.guard_tiers([f])
    assert len(out) == 1
    tr = out[0].details.get("trust")
    assert isinstance(tr, dict)
    assert tr["decider"] == "verdictcheck"
    assert tr["theorems"]
    assert "A-GRID-WRAP" in tr["assumptions"]


def test_verify_fuzzcheck_certificate(tmp_path: Path):
    good = decider_certificate(
        "fuzzcheck",
        {"kind": "numeric", "tier": CONFIRMED, "source": "fuzz", "kernel": "right_shift"},
        {"request": "id=0 op=torch.right_shift dt=int32 odt=int32 gpu=-12 ref=-1 x=-12 y=32"},
    )
    bad = decider_certificate(
        "fuzzcheck",
        {"kind": "numeric", "tier": CONFIRMED, "source": "fuzz", "kernel": "right_shift"},
        {"request": "id=0 op=torch.right_shift dt=int32 odt=int32 gpu=-1 ref=-1 x=-12 y=32"},
    )
    assert good["finding"]["trust"]["decider"] == "fuzzcheck"
    p_good, (v_good, _) = _check(tmp_path, "fuzz_good", good)
    p_bad, (v_bad, _) = _check(tmp_path, "fuzz_bad", bad)
    assert v_good == VERIFIED
    assert v_bad == REFUTED
    assert cli.main(["verify", str(p_good)]) == 0
    assert cli.main(["verify", str(p_bad)]) == 1


def test_verify_observed_certificates(tmp_path: Path):
    obs_ok = decider_certificate(
        "observed",
        {"kind": "large-tensor", "tier": CONFIRMED, "source": "observed", "kernel": "big_op"},
        {"op": "observed", "request": {"path": "large-tensor", "gpu": [False, False, False], "cpu": True}},
    )
    obs_bad = decider_certificate(
        "observed",
        {"kind": "large-tensor", "tier": CONFIRMED, "source": "observed", "kernel": "big_op"},
        {"op": "observed", "request": {"path": "large-tensor", "gpu": [False, False, False], "cpu": False}},
    )
    assert _check(tmp_path, "obs_ok", obs_ok)[1][0] == VERIFIED
    assert _check(tmp_path, "obs_bad", obs_bad)[1][0] == REFUTED

    bf_ok = decider_certificate(
        "observed",
        {"kind": "kernel-build-failed", "tier": DEFINITE, "source": "build-fail", "kernel": "missing_k"},
        {"op": "build-fail", "request": {
            "library_path": "/opt/lib/custom.metallib",
            "caller_image": "/opt/lib/libfoo.dylib",
            "name": "missing_k",
            "error": "Failed to find function missing_k in library",
            "stderr_tail": "RuntimeError: Failed to find function missing_k in library",
            "exit_code": 1,
        }},
    )
    bf_probe = decider_certificate(
        "observed",
        {"kind": "kernel-build-failed", "tier": DEFINITE, "source": "build-fail", "kernel": "missing_k"},
        {"op": "build-fail", "request": {
            "library_path": "/opt/lib/custom.metallib",
            "caller_image": "/opt/lib/libfoo.dylib",
            "name": "missing_k",
            "error": "Failed to find function missing_k in library",
            "stderr_tail": "",
            "exit_code": 0,
        }},
    )
    assert _check(tmp_path, "bf_ok", bf_ok)[1][0] == VERIFIED
    assert _check(tmp_path, "bf_probe", bf_probe)[1][0] == REFUTED

    ki_ok = decider_certificate(
        "observed",
        {"kind": "kernel-identity-mismatch", "tier": DEFINITE, "source": "kernel-identity", "kernel": "k"},
        {"op": "kernel-identity", "request": {
            "expected_source": "out[i] = a[i] + 1;",
            "pipeline_source": "out[i] = a[i] * 2;",
            "lazy": False,
            "ambiguous": False,
            "apple": False,
            "dispatches_in_call": 1,
        }},
    )
    ki_lazy = decider_certificate(
        "observed",
        {"kind": "kernel-identity-mismatch", "tier": DEFINITE, "source": "kernel-identity", "kernel": "k"},
        {"op": "kernel-identity", "request": {
            "expected_source": "out[i] = a[i] + 1;",
            "pipeline_source": "out[i] = a[i] * 2;",
            "lazy": True,
            "ambiguous": False,
            "apple": False,
            "dispatches_in_call": 1,
        }},
    )
    assert _check(tmp_path, "ki_ok", ki_ok)[1][0] == VERIFIED
    assert _check(tmp_path, "ki_lazy", ki_lazy)[1][0] == REFUTED


def _write_api_recording(
    tmp_path: Path, name: str, events: list[dict], meta: list[dict] | None = None
) -> Path:
    rec = tmp_path / name
    rec.write_text("")
    Path(f"{rec}.events.jsonl").write_text("".join(json.dumps(e) + "\n" for e in events))
    if meta is not None:
        Path(f"{rec}.meta.jsonl").write_text("".join(json.dumps(m) + "\n" for m in meta))
    return rec


def test_verify_apicheck_certificates(tmp_path: Path):
    uaf_ok_rec = _write_api_recording(tmp_path, "rec_uaf_ok", [
        {"pid": 1, "epoch": 0, "n": 0, "ev": "cb", "cb": 1, "q": 10, "unretained": 1},
        {"pid": 1, "epoch": 0, "n": 1, "ev": "enc", "enc": 100, "cb": 1, "kind": "blit"},
        {"pid": 1, "epoch": 0, "n": 2, "ev": "blit", "cb": 1, "enc": 100, "dst": ["b1", 99], "size": 64},
        {"pid": 1, "epoch": 0, "n": 3, "ev": "commit", "cb": 1},
        {"pid": 1, "epoch": 0, "n": 5, "ev": "release", "uid": 99, "how": "free", "pending": [[1, 2, True]]},
    ])
    uaf_bad_rec = _write_api_recording(tmp_path, "rec_uaf_bad", [
        {"pid": 1, "epoch": 0, "n": 0, "ev": "cb", "cb": 1, "q": 10, "unretained": 1},
        {"pid": 1, "epoch": 0, "n": 1, "ev": "enc", "enc": 100, "cb": 1, "kind": "blit"},
        {"pid": 1, "epoch": 0, "n": 2, "ev": "blit", "cb": 1, "enc": 100, "dst": ["b1", 99], "size": 64},
        {"pid": 1, "epoch": 0, "n": 3, "ev": "commit", "cb": 1},
        {"pid": 1, "epoch": 0, "n": 4, "ev": "complete", "cb": 1, "status": 4},
        {"pid": 1, "epoch": 0, "n": 5, "ev": "release", "uid": 99, "how": "free", "pending": [[1, 4, True]]},
    ])
    uaf_disp_rec = _write_api_recording(tmp_path, "rec_uaf_disp", [
        {"pid": 1, "epoch": 0, "n": 0, "ev": "cb", "cb": 1, "q": 10, "unretained": 1},
        {"pid": 1, "epoch": 0, "n": 1, "ev": "enc", "enc": 100, "cb": 1, "kind": "compute"},
        {"pid": 1, "epoch": 0, "n": 2, "ev": "dispatch", "cb": 1, "enc": 100, "bufs": [["b1", 99]]},
        {"pid": 1, "epoch": 0, "n": 3, "ev": "commit", "cb": 1},
        {"pid": 1, "epoch": 0, "n": 5, "ev": "release", "uid": 99, "how": "free", "pending": [[1, 2, True]]},
    ])
    uaf_ok = decider_certificate(
        "apicheck",
        {"kind": "use-after-free", "tier": DEFINITE, "source": "api-lifetime", "kernel": "k"},
        {"events": [str(uaf_ok_rec), 1, 0]},
    )
    uaf_bad = decider_certificate(
        "apicheck",
        {"kind": "use-after-free", "tier": DEFINITE, "source": "api-lifetime", "kernel": "k"},
        {"events": [str(uaf_bad_rec), 1, 0]},
    )
    uaf_inline = decider_certificate(
        "apicheck",
        {"kind": "use-after-free", "tier": DEFINITE, "source": "api-lifetime", "kernel": "k"},
        {
            "cbs": [[1, 10, True, 1, None, None, None, False]],
            "releases": [[5, 99, "free", [[1, 2, True, True]]]],
        },
    )
    uaf_forged_air = decider_certificate(
        "apicheck",
        {"kind": "use-after-free", "tier": DEFINITE, "source": "api-lifetime", "kernel": "k"},
        {"events": [str(uaf_disp_rec), 1, 0], "quiet": [2], "uses": [[2, 99]]},
    )
    assert _check(tmp_path, "uaf_ok", uaf_ok)[1][0] == VERIFIED
    assert _check(tmp_path, "uaf_bad", uaf_bad)[1][0] == REFUTED
    assert _check(tmp_path, "uaf_inline", uaf_inline)[1][0] == UNCHECKED
    assert _check(tmp_path, "uaf_forged_air", uaf_forged_air)[1][0] == REFUTED

    conc_ok_rec = _write_api_recording(tmp_path, "rec_conc_ok", [
        {"pid": 1, "epoch": 0, "n": 0, "ev": "concurrent", "tid": 101, "other_tid": 202},
    ])
    conc_bad_rec = _write_api_recording(tmp_path, "rec_conc_bad", [
        {"pid": 1, "epoch": 0, "n": 0, "ev": "concurrent", "tid": 101, "other_tid": 101},
    ])
    conc_ok = decider_certificate(
        "apicheck",
        {"kind": "api-concurrent-use", "tier": DEFINITE, "source": "api-concurrent", "kernel": "k"},
        {"events": [str(conc_ok_rec), 1, 0]},
    )
    conc_bad = decider_certificate(
        "apicheck",
        {"kind": "api-concurrent-use", "tier": DEFINITE, "source": "api-concurrent", "kernel": "k"},
        {"events": [str(conc_bad_rec), 1, 0]},
    )
    assert _check(tmp_path, "conc_ok", conc_ok)[1][0] == VERIFIED
    assert _check(tmp_path, "conc_bad", conc_bad)[1][0] == REFUTED

    val_ok_rec = _write_api_recording(
        tmp_path, "rec_val_ok",
        [{"pid": 1, "epoch": 0, "n": 0, "ev": "cb", "cb": 1}],
        [{"pid": 1, "epoch": 0, "phase": "note", "what": "api-validation",
          "message": "Compute Function(k): missing Buffer binding at index 0"}],
    )
    val_bad_rec = _write_api_recording(
        tmp_path, "rec_val_bad",
        [{"pid": 1, "epoch": 0, "n": 0, "ev": "cb", "cb": 1}],
        [{"pid": 1, "epoch": 0, "phase": "note", "what": "api-validation",
          "message": "unrelated benign log line"}],
    )
    val_ok = decider_certificate(
        "apicheck",
        {"kind": "gpu-validation", "tier": DEFINITE, "source": "api-validation", "kernel": "k"},
        {"events": [str(val_ok_rec), 1, 0]},
    )
    val_bad = decider_certificate(
        "apicheck",
        {"kind": "gpu-validation", "tier": DEFINITE, "source": "api-validation", "kernel": "k"},
        {"events": [str(val_bad_rec), 1, 0]},
    )
    assert _check(tmp_path, "val_ok", val_ok)[1][0] == VERIFIED
    assert _check(tmp_path, "val_bad", val_bad)[1][0] == REFUTED


def test_verify_hazardcheck_certificates(tmp_path: Path):
    launch_ok = decider_certificate(
        "hazardcheck",
        {"kind": "launch-limit", "tier": DEFINITE, "source": "hazard-launch", "kernel": "k"},
        {"kind": "launch", "row": [[2048, 1, 1], 1024, True, 0, 0]},
    )
    launch_bad = decider_certificate(
        "hazardcheck",
        {"kind": "launch-limit", "tier": DEFINITE, "source": "hazard-launch", "kernel": "k"},
        {"kind": "launch", "row": [[256, 1, 1], 1024, True, 0, 0]},
    )
    launch_short = decider_certificate(
        "hazardcheck",
        {"kind": "launch-limit", "tier": DEFINITE, "source": "hazard-launch", "kernel": "k"},
        {"kind": "launch", "row": [[2048, 1, 1], 1024, True, 0]},
    )
    assert _check(tmp_path, "hz_launch_ok", launch_ok)[1][0] == VERIFIED
    assert _check(tmp_path, "hz_launch_bad", launch_bad)[1][0] == REFUTED
    assert _check(tmp_path, "hz_launch_short", launch_short)[1][0] == UNCHECKED

    unw_ok = decider_certificate(
        "hazardcheck",
        {"kind": "unwritten-read", "tier": DEFINITE, "source": "hazard-unwritten", "kernel": "k"},
        {"kind": "unwritten", "row": [True, True, False, False, False, True]},
    )
    unw_bad = decider_certificate(
        "hazardcheck",
        {"kind": "unwritten-read", "tier": DEFINITE, "source": "hazard-unwritten", "kernel": "k"},
        {"kind": "unwritten", "row": [True, True, False, False, False, False]},
    )
    assert _check(tmp_path, "hz_unw_ok", unw_ok)[1][0] == VERIFIED
    assert _check(tmp_path, "hz_unw_bad", unw_bad)[1][0] == REFUTED

    gpu_trace = {
        "cbs": [[1, 10, 1, None, 2, None], [2, 10, 4, None, 5, None]],
        "encs": [[100, 1, 0, True, False], [200, 2, 3, True, False]],
        "ops": [[0, 100, 1, [7]], [3, 200, 2, [7]]],
        "may_write": [],
        "untracked": [],
        "barriers": [],
        "fence_updates": [],
        "fence_waits": [],
        "signals": [],
        "waits": [],
        "host_events": [],
        "host_signals": [],
        "mlx": [],
    }
    ge_ok = decider_certificate(
        "hazardcheck",
        {"kind": "gpu-error", "tier": CONFIRMED, "source": "hazard-gpu-error", "kernel": "k"},
        {"kind": "gpu_error", "trace": gpu_trace, "row": [1, 3, True]},
    )
    ge_bad = decider_certificate(
        "hazardcheck",
        {"kind": "gpu-error", "tier": CONFIRMED, "source": "hazard-gpu-error", "kernel": "k"},
        {"kind": "gpu_error", "trace": gpu_trace, "row": [1, 1, True]},
    )
    assert _check(tmp_path, "hz_ge_ok", ge_ok)[1][0] == VERIFIED
    assert _check(tmp_path, "hz_ge_bad", ge_bad)[1][0] == REFUTED


OVF_BUG_LL = """\
target datalayout = "e-p:64:64:64-i1:8:8-i8:8:8-i16:16:16-i32:32:32-i64:64:64-f32:32:32"
define void @ovf_k(float addrspace(1)* %out, i32 %tid) {
entry:
  %idx = mul i32 %tid, 1048576
  %ext = zext i32 %idx to i64
  %p = getelementptr inbounds float, float addrspace(1)* %out, i64 %ext
  store float 1.0, float addrspace(1)* %p, align 4
  ret void
}
!air.kernel = !{!0}
!0 = !{void (float addrspace(1)*, i32)* @ovf_k, !1, !2}
!1 = !{}
!2 = !{!3, !4}
!3 = !{i32 0, !"air.buffer", !"air.location_index", i32 0, i32 1, !"air.read_write", !"air.address_space", i32 1}
!4 = !{i32 1, !"air.thread_position_in_grid"}
"""

OVF_CLEAN_LL = """\
target datalayout = "e-p:64:64:64-i1:8:8-i8:8:8-i16:16:16-i32:32:32-i64:64:64-f32:32:32"
define void @ovf_clean(float addrspace(1)* %out, i32 %tid) {
entry:
  %t64 = zext i32 %tid to i64
  %idx = mul i64 %t64, 1048576
  %p = getelementptr inbounds float, float addrspace(1)* %out, i64 %idx
  store float 1.0, float addrspace(1)* %p, align 4
  ret void
}
!air.kernel = !{!0}
!0 = !{void (float addrspace(1)*, i32)* @ovf_clean, !1, !2}
!1 = !{}
!2 = !{!3, !4}
!3 = !{i32 0, !"air.buffer", !"air.location_index", i32 0, i32 1, !"air.read_write", !"air.address_space", i32 1}
!4 = !{i32 1, !"air.thread_position_in_grid"}
"""


def test_verify_overflowcheck_certificate(tmp_path: Path):
    bug_ll = tmp_path / "ovf_bug.ll"
    bug_ll.write_text(OVF_BUG_LL)
    clean_ll = tmp_path / "ovf_clean.ll"
    clean_ll.write_text(OVF_CLEAN_LL)

    good = decider_certificate(
        "overflowcheck",
        {"kind": "index-overflow", "tier": DEFINITE, "source": "overflow", "kernel": "ovf_k"},
        {
            "kernel": "ovf_k",
            "recorded": True,
            "tptg": [1, 1, 1],
            "tgpg": [4097, 1, 1],
            "tpg": [4097, 1, 1],
            "cap": 1 << 36,
        },
        air_path=bug_ll,
    )
    clean = decider_certificate(
        "overflowcheck",
        {"kind": "index-overflow", "tier": DEFINITE, "source": "overflow", "kernel": "ovf_clean"},
        {
            "kernel": "ovf_clean",
            "recorded": True,
            "tptg": [1, 1, 1],
            "tgpg": [4097, 1, 1],
            "tpg": [4097, 1, 1],
            "cap": 1 << 36,
        },
        air_path=clean_ll,
    )
    tampered = dict(good, air_sha256="0" * 64)

    assert _check(tmp_path, "ovf_good", good)[1][0] == VERIFIED
    assert _check(tmp_path, "ovf_clean", clean)[1][0] == REFUTED
    assert _check(tmp_path, "ovf_tampered", tampered)[1][0] == UNCHECKED


def test_c5_decider_cert_tampered_and_missing_provenance_rejected(tmp_path: Path):
    """C5: stripped tier, air_sha256, kernel mismatch, and source/op mismatches fail closed."""
    bug_ll = tmp_path / "ovf_bug.ll"
    bug_ll.write_text(OVF_BUG_LL)

    # 1. Missing finding.tier fails closed on all decider certificates
    fuzz_no_tier = decider_certificate(
        "fuzzcheck",
        {"kind": "numeric", "tier": CONFIRMED, "source": "fuzz", "kernel": "right_shift"},
        {"request": "id=0 op=torch.right_shift dt=int32 odt=int32 gpu=-12 ref=-1 x=-12 y=32"},
    )
    del fuzz_no_tier["finding"]["tier"]
    assert _check(tmp_path, "fuzz_no_tier", fuzz_no_tier)[1][0] == UNCHECKED

    # 2. Missing air_sha256 in overflowcheck certificate fails closed
    ovf_no_sha = decider_certificate(
        "overflowcheck",
        {"kind": "index-overflow", "tier": DEFINITE, "source": "overflow", "kernel": "ovf_k"},
        {
            "kernel": "ovf_k",
            "recorded": True,
            "tptg": [1, 1, 1],
            "tgpg": [4097, 1, 1],
            "tpg": [4097, 1, 1],
            "cap": 1 << 36,
        },
        air_path=bug_ll,
    )
    del ovf_no_sha["air_sha256"]
    v_ns, why_ns = _check(tmp_path, "ovf_no_sha", ovf_no_sha)[1]
    assert v_ns == UNCHECKED and "air_sha256" in why_ns

    # 3. Mismatched finding.kernel vs payload.kernel in overflowcheck fails closed
    ovf_bad_k = decider_certificate(
        "overflowcheck",
        {"kind": "index-overflow", "tier": DEFINITE, "source": "overflow", "kernel": "other_k"},
        {
            "kernel": "ovf_k",
            "recorded": True,
            "tptg": [1, 1, 1],
            "tgpg": [4097, 1, 1],
            "tpg": [4097, 1, 1],
            "cap": 1 << 36,
        },
        air_path=bug_ll,
    )
    v_bk, why_bk = _check(tmp_path, "ovf_bad_k", ovf_bad_k)[1]
    assert v_bk == UNCHECKED and "differs from payload.kernel" in why_bk

    # 4. Mismatched finding.source vs payload.kind in hazardcheck fails closed
    hz_mismatch = decider_certificate(
        "hazardcheck",
        {"kind": "launch-limit", "tier": DEFINITE, "source": "hazard-host", "kernel": "k"},
        {"kind": "launch", "row": [[2048, 1, 1], 1024, True, 0, 0]},
    )
    assert _check(tmp_path, "hz_mismatch", hz_mismatch)[1][0] == UNCHECKED

    # 5. Mismatched finding.source vs op in observed build-fail / kernel-identity fails closed
    bf_mismatch = decider_certificate(
        "observed",
        {"kind": "kernel-build-failed", "tier": DEFINITE, "source": "observed", "kernel": "missing_k"},
        {"op": "build-fail", "request": {
            "library_path": "/opt/lib/custom.metallib",
            "caller_image": "/opt/lib/libfoo.dylib",
            "name": "missing_k",
            "error": "Failed to find function missing_k in library",
            "stderr_tail": "RuntimeError: Failed to find function missing_k in library",
            "exit_code": 1,
        }},
    )
    assert _check(tmp_path, "bf_mismatch", bf_mismatch)[1][0] == UNCHECKED


def test_decider_cert_seals_under_own_decider_not_airlean_check_sem(tmp_path, monkeypatch):
    """Verifying a decider certificate must derive its seal strictly from the verified Lean
    decision (never copying untrusted finding.* fields or forging airlean-check/sem seals)."""
    from airlean.lean import seal

    cert = decider_certificate(
        "observed",
        {"kind": "kernel-build-failed", "tier": DEFINITE, "source": "build-fail", "kernel": "missing_k"},
        {"op": "build-fail", "request": {
            "library_path": "/opt/lib/custom.metallib",
            "caller_image": "/opt/lib/libfoo.dylib",
            "name": "missing_k",
            "error": "Failed to find function missing_k in library",
            "stderr_tail": "RuntimeError: Failed to find function missing_k in library",
            "exit_code": 1,
        }},
    )
    with seal.session() as log:
        v, _ = _check(tmp_path, "seal_dec", cert)[1]
        assert v == VERIFIED
        recs = [json.loads(ln) for ln in Path(log).read_text().splitlines() if ln.strip()]
        assert recs and all(
            r["decider"] == "verdictcheck" and r["source"] == "build-fail"
            and r["kind"] == "kernel-build-failed" and r["tier"] == DEFINITE
            and r["kernel"] == "missing_k"
            for r in recs
        ), recs

    # Tampering fuzzcheck finding.source/kind to forge a sem oob-write seal fails closed
    forged_fuzz = decider_certificate(
        "fuzzcheck",
        {"kind": "oob-write", "tier": CONFIRMED, "source": "sem", "kernel": "victim"},
        {"request": "id=0 op=torch.right_shift dt=int32 odt=int32 gpu=-12 ref=-1 x=-12 y=32"},
    )
    with seal.session() as log:
        v_f, _ = _check(tmp_path, "forged_fuzz", forged_fuzz)[1]
        assert v_f == UNCHECKED
        assert Path(log).read_text().strip() == ""

    # Escalating build-fail finding.tier to confirmed or changing kernel fails closed
    bad_bf_tier = decider_certificate(
        "observed",
        {"kind": "kernel-build-failed", "tier": CONFIRMED, "source": "build-fail", "kernel": "missing_k"},
        cert["payload"],
    )
    assert _check(tmp_path, "bad_bf_tier", bad_bf_tier)[1][0] == UNCHECKED
    bad_bf_kern = decider_certificate(
        "observed",
        {"kind": "kernel-build-failed", "tier": DEFINITE, "source": "build-fail", "kernel": "other_k"},
        cert["payload"],
    )
    assert _check(tmp_path, "bad_bf_kern", bad_bf_kern)[1][0] == UNCHECKED

    # Guard certificates verify report invariants only and must never mint a seal record
    guard_cert = decider_certificate(
        "observed",
        {"kind": "launch-limit", "tier": DEFINITE, "source": "launch", "kernel": "big_grid"},
        {"op": "guard", "finding": {
            "kind": "launch-limit", "tier": DEFINITE, "kernel": "big_grid", "line": None,
            "details": {
                "source": "launch", "rule": "grid-axis-wrap", "kind": "threadgroups",
                "grid": [(1 << 26) + 3, 1, 1], "tpt": [64, 1, 1],
                "threadgroups_launched": (1 << 26) + 3, "threadgroups_executed": 3,
            },
        }},
    )
    with seal.session() as log:
        v_g, _ = _check(tmp_path, "guard_cert", guard_cert)[1]
        assert v_g == VERIFIED
        assert Path(log).read_text().strip() == ""

    # apicheck without recording events fails closed and mints no seal
    inline_api = decider_certificate(
        "apicheck",
        {"kind": "use-after-free", "tier": DEFINITE, "source": "api-lifetime", "kernel": "k"},
        {
            "cbs": [[1, 10, True, 1, None, None, None, False]],
            "releases": [[5, 99, "free", [[1, 2, True, True]]]],
        },
    )
    with seal.session() as log:
        v_ia, _ = _check(tmp_path, "inline_api", inline_api)[1]
        assert v_ia == UNCHECKED
        assert Path(log).read_text().strip() == ""

    # apicheck api-validation rejects kernel mismatch
    bad_api_k_rec = _write_api_recording(
        tmp_path, "rec_bad_api_k",
        [{"pid": 1, "epoch": 0, "n": 0, "ev": "cb", "cb": 1}],
        [{"pid": 1, "epoch": 0, "phase": "note", "what": "api-validation",
          "message": "Compute Function(real_k): missing Buffer binding at index 0"}],
    )
    bad_api_k = decider_certificate(
        "apicheck",
        {"kind": "gpu-validation", "tier": DEFINITE, "source": "api-validation", "kernel": "other_k"},
        {"events": [str(bad_api_k_rec), 1, 0]},
    )
    assert _check(tmp_path, "bad_api_k", bad_api_k)[1][0] == UNCHECKED
