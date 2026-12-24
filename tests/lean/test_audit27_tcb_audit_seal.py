"""Tests for Wave 2C TCB audit, certificate bitcode binding, seal nonce/dispatchKey binding,
and `.ll <-> .metallib` / `Print.module -> Parse.parseModule` round-trip fidelity."""
from __future__ import annotations

import hashlib
import importlib.util
import json
import re
import shutil
import subprocess
import tomllib
from pathlib import Path

import pytest

from airlean.air.compile import compile_metal, verify_ll_roundtrip
from airlean.dispatch import CONFIRMED, DEFINITE, BufferBinding, Dispatch, Finding
from airlean.engine import pipeline, verify
from airlean.errors import ToolError
from airlean.hazard import apicheck
from airlean.hazard.trace import Trace
from airlean.lean import exe as leanexe
from airlean.lean import seal, verdict
from airlean.paths import REPO

pytestmark = pytest.mark.lean


# --------------------------------------------------------------------------- P0-9: StatementsAudit & --no-wildcard


def test_statements_audit_passes_and_matches_toml():
    """`cd lean && lake env lean StatementsAudit.lean` verifies all headline theorems and `Cmd.*`
    constants, and stays in sync with `docs/audit/statements.toml`."""
    toml_path = REPO / "docs" / "audit" / "statements.toml"
    lean_path = REPO / "lean" / "StatementsAudit.lean"
    assert toml_path.is_file(), f"missing {toml_path}"
    assert lean_path.is_file(), f"missing {lean_path}"

    doc = tomllib.loads(toml_path.read_text(encoding="utf-8"))
    toml_theorems = [t["name"] for t in doc["theorem"]]
    assert len(toml_theorems) >= 40
    assert len(toml_theorems) == len(set(toml_theorems)), "duplicate theorem in statements.toml"

    lean_text = lean_path.read_text(encoding="utf-8")
    section = lean_text.rsplit("\n#audit_statements\n", 1)[1]
    lean_theorems = [
        ln.strip()
        for ln in section.splitlines()
        if ln.strip() and not ln.strip().startswith("--")
    ]
    assert set(toml_theorems) == set(lean_theorems), (
        f"statements.toml vs StatementsAudit.lean drift: "
        f"only_toml={set(toml_theorems) - set(lean_theorems)}, "
        f"only_lean={set(lean_theorems) - set(toml_theorems)}"
    )

    from conftest import lean_bin

    lean_bin("AIRLean", "verdictcheck")
    lk = leanexe.lake()
    assert lk is not None, "lake not found"
    r = subprocess.run(
        [lk, "env", "lean", "StatementsAudit.lean"],
        cwd=REPO / "lean",
        capture_output=True,
        text=True,
        timeout=300,
    )
    assert r.returncode == 0, f"StatementsAudit.lean failed:\n{r.stdout}\n{r.stderr}"
    m = re.search(
        r"statements audit: (\d+) headline theorems, (\d+) Trust\.citedTheorems, "
        r"(\d+) core theorems \(TrustedClosure\), and (\d+) Cmd constants verified",
        r.stdout,
    )
    assert m is not None, f"missing summary line in output:\n{r.stdout}"
    assert int(m.group(1)) == len(lean_theorems)
    assert int(m.group(2)) > 0
    assert int(m.group(3)) > 0
    assert int(m.group(4)) > 0


def test_arch_lint_no_wildcard_passes_and_catches_wildcard_mutant(tmp_path: Path):
    """`scripts/arch_lint.py --no-wildcard` exits 0 on the real repo and catches an injected
    wildcard arm in a closed inductive classifier."""
    script = REPO / "scripts" / "arch_lint.py"
    r = subprocess.run(
        ["python3", str(script), "--no-wildcard"],
        cwd=REPO,
        capture_output=True,
        text=True,
        timeout=60,
    )
    assert r.returncode == 0, r.stdout + r.stderr
    assert "clean" in r.stdout

    # Load arch_lint module and run `_check_no_wildcard_classifiers` on a mutated shadow tree.
    spec = importlib.util.spec_from_file_location("arch_lint_mod", script)
    assert spec and spec.loader
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)

    needed = {rel for rel, _, _ in mod.NO_WILDCARD_CLASSIFIERS} | {
        rel for rel, _, _ in mod.FAIL_CLOSED_DISPATCHERS
    }
    for rel in needed:
        dst = tmp_path / rel
        dst.parent.mkdir(parents=True, exist_ok=True)
        shutil.copy2(REPO / rel, dst)
    assert mod._check_no_wildcard_classifiers(tmp_path) == []

    # Inject a wildcard fallback into AssumptionCategory.toString
    assump = tmp_path / "lean/AIRLean/Verdict/Assumptions.lean"
    orig = assump.read_text(encoding="utf-8")
    mutated = orig.replace('  | .api => "api"', '  | _ => "api"', 1)
    assert mutated != orig
    assump.write_text(mutated, encoding="utf-8")
    errs = mod._check_no_wildcard_classifiers(tmp_path)
    assert any("AssumptionCategory.toString" in e and "wildcard" in e for e in errs), errs


# --------------------------------------------------------------------------- P0-10a: Rec/Cert.lean bitcode_sha256


def test_v2_metallib_cert_missing_bitcode_rejected_even_when_metallib_absent(tmp_path: Path):
    """A v2 `metallib` certificate that omits `bitcode_sha256` MUST fail closed (`cannot check`)
    even when `d.libraryPath` does not exist on disk (never silently degrading to `air_sha256`)."""
    from conftest import lean_bin

    bins = lean_bin("airlean-check")
    missing_mlib = tmp_path / "deleted.metallib"
    assert not missing_mlib.exists()

    air = tmp_path / "k.ll"
    air.write_text("; placeholder AIR\n", encoding="utf-8")

    d = Dispatch(
        kernel="k",
        library_kind="metallib",
        library_path=str(missing_mlib),
        dispatch_kind="threads",
        grid=(4, 1, 1),
        threads_per_threadgroup=(4, 1, 1),
        pid=1,
        epoch=0,
        seq=0,
        buffers=[
            BufferBinding(0, 16, buffer_id="0xa", alloc_length=16, data=bytes(16), data_valid=True),
        ],
    )
    rec = tmp_path / "r.jsonl"
    raw = d.to_json().encode("utf-8")
    rec.write_bytes(raw + b"\n")
    line_info = {"offset": 0, "sha256": hashlib.sha256(raw).hexdigest()}

    base_cert = {
        "schema": "airlean-witness",
        "schema_version": 2,
        "recording": str(rec),
        "dispatch": {
            "pid": 1,
            "epoch": 0,
            "seq": 0,
            "kernel": "k",
            "code": "-",
            "kind": "threads",
            "grid": [4, 1, 1],
            "tpt": [4, 1, 1],
            "line": line_info,
            "source_sha256": None,
            "library_path": str(missing_mlib),
        },
        "air_sha256": hashlib.sha256(air.read_bytes()).hexdigest(),
        "air_path": str(air),
        "inputs": verify.input_hashes(d, d),
        "witness": {"threadgroups": [[0, 0, 0]]},
        "schedule": {"barrier_phase_order": None, "simd_lane_order": None},
        "finding": {
            "kind": "oob-read",
            "tier": "definite",
            "line": 7,
            "source": "sem",
            "thread": [[0, 0, 0], [0, 0, 0]],
            "other_thread": None,
            "fact": {"alloc": "buffer(0) 'a'", "offset": 16, "bytes": 4, "size": 16},
        },
    }

    def run_check(cert_obj: dict, name: str) -> tuple[str, str]:
        p = tmp_path / f"{name}.json"
        p.write_text(json.dumps(cert_obj), encoding="utf-8")
        r = subprocess.run(
            [str(bins / "airlean-check"), str(p)],
            capture_output=True,
            text=True,
            timeout=60,
        )
        verdict_str = r.stdout.split(":")[0]
        assert r.returncode == {"verified": 0, "refuted": 1, "cannot check": 3}[verdict_str], (
            r.stdout + r.stderr
        )
        return verdict_str, r.stdout

    # 1. Missing bitcode_sha256 on v2 metallib cert with absent .metallib -> fails closed BEFORE replay
    v1, out1 = run_check(base_cert, "v2_missing_bc")
    assert v1 == "cannot check" and "bitcode_sha256" in out1, out1

    # 2. Empty string bitcode_sha256 on v2 metallib cert with absent .metallib -> fails closed
    empty_bc = dict(base_cert, bitcode_sha256="")
    v2, out2 = run_check(empty_bc, "v2_empty_bc")
    assert v2 == "cannot check" and "bitcode_sha256" in out2, out2

    # 3. Non-empty bitcode_sha256 with absent .metallib -> fails closed ("metallib is gone")
    with_bc = dict(base_cert, bitcode_sha256="a" * 64)
    v3, out3 = run_check(with_bc, "v2_gone_lib")
    assert v3 == "cannot check" and "metallib is gone" in out3, out3

    # 4. Legacy v1 metallib cert without bitcode_sha256 still proceeds past provenance check to replay
    v1_cert = {k: v for k, v in base_cert.items() if k not in ("witness", "schedule")}
    v1_cert["schema_version"] = 1
    v4, out4 = run_check(v1_cert, "v1_legacy")
    assert v4 == "cannot check" and "replay:" in out4, out4


# --------------------------------------------------------------------------- P0-10b: Verdict/Seal.lean nonce & dispatchKey


def test_seal_nonce_and_dispatch_key_binding(tmp_path: Path, monkeypatch):
    """`Verdict/Seal.lean` enforces `nonce` and `dispatchKey` matching when set on a claim,
    rejecting mismatches while preserving legacy `none` backwards compatibility."""
    log = tmp_path / "seals.jsonl"

    def make_finding(*, nonce=None, dispatch_key=None) -> Finding:
        det = {"source": "sem", "rule": "out-of-bounds"}
        if nonce is not None:
            det["nonce"] = nonce
        if dispatch_key is not None:
            det["dispatch_key"] = dispatch_key
        return Finding(
            "oob-read",
            DEFINITE,
            "k",
            "oob",
            line=5,
            thread=((0, 0, 0), (0, 0, 0)),
            details=det,
        )

    def write_rec(**extra) -> None:
        rec = {
            "decider": "airlean-check",
            "source": "sem",
            "kind": "oob-read",
            "tier": DEFINITE,
            "kernel": "k",
            "line": 5,
            "rule": "out-of-bounds",
            **extra,
        }
        log.write_text(json.dumps(rec) + "\n", encoding="utf-8")

    def check(findings, *, req_nonce=None):
        req = {
            "op": "verify_seals",
            "seal_log": str(log),
            "findings": [seal._claim(f) for f in findings],
        }
        if req_nonce is not None:
            req["nonce"] = req_nonce
        return verdict.decide("seal nonce/dispatchKey test", req)

    # 1. Legacy record (no nonce, no dispatch_key) matches legacy claim
    write_rec()
    assert check([make_finding()])["ok"] is True

    # 2. Claim with nonce rejects legacy record (nonce=none) and mismatched nonce, accepts exact match
    assert check([make_finding(nonce="sess-1")])["ok"] is False
    write_rec(nonce="sess-2")
    assert check([make_finding(nonce="sess-1")])["ok"] is False
    write_rec(nonce="sess-1")
    assert check([make_finding(nonce="sess-1")])["ok"] is True
    # Legacy claim (nonce=none) still matches a record carrying a nonce
    assert check([make_finding()])["ok"] is True

    # 3. Request-level nonce applies to claims without explicit nonce
    write_rec(nonce="sess-req")
    assert check([make_finding()], req_nonce="sess-req")["ok"] is True
    assert check([make_finding()], req_nonce="sess-other")["ok"] is False

    # 4. Claim with dispatch_key rejects missing/mismatched dispatch_key, accepts exact match
    write_rec(nonce="sess-1")
    assert check([make_finding(nonce="sess-1", dispatch_key="1:0:7")])["ok"] is False
    write_rec(nonce="sess-1", dispatch_key="1:0:8")
    assert check([make_finding(nonce="sess-1", dispatch_key="1:0:7")])["ok"] is False
    write_rec(nonce="sess-1", dispatch_key="1:0:7")
    assert check([make_finding(nonce="sess-1", dispatch_key="1:0:7")])["ok"] is True

    # 5. Live `seal.session(nonce=...)` + `AIRLEAN_SEAL_NONCE` propagation through a real Lean decider
    assert seal.active_nonce() is None and pipeline.seal_nonce() is None
    with seal.session(nonce="live-nonce-abc") as live_log:
        assert seal.active_nonce() == "live-nonce-abc"
        assert pipeline.seal_nonce() == "live-nonce-abc"
        t = Trace(pid=1, epoch=0)
        msg = "Compute Function(nonce_k): missing Buffer binding at index 1 for buf."
        api_fs = apicheck.check_validation(t, {"validation": [msg]})
        assert len(api_fs) == 1 and api_fs[0].tier == DEFINITE
        written = [json.loads(ln) for ln in Path(live_log).read_text(encoding="utf-8").splitlines() if ln.strip()]
        assert written and all(r.get("nonce") == "live-nonce-abc" for r in written), written
        seal.verify_seals(api_fs, live_log)

        # Replay of the same seal log under a different session nonce must be rejected
        copied_log = tmp_path / "copied_live.jsonl"
        shutil.copy2(live_log, copied_log)
    assert seal.active_nonce() is None and pipeline.seal_nonce() is None

    with pytest.raises(ToolError, match="unsealed"):
        seal.verify_seals(api_fs, copied_log, nonce="different-nonce-xyz")
    # Same nonce succeeds
    seal.verify_seals(api_fs, copied_log, nonce="live-nonce-abc")

    # 6. Env `AIRLEAN_SEAL_NONCE` propagation in `seal._claim` and `pipeline.seal_nonce`
    monkeypatch.setenv("AIRLEAN_SEAL_NONCE", "env-nonce-99")
    assert seal.active_nonce() == "env-nonce-99"
    assert pipeline.seal_nonce() == "env-nonce-99"
    c_env = seal._claim(Finding("oob-read", CONFIRMED, "k", "x", line=3))
    assert c_env["nonce"] == "env-nonce-99"


# --------------------------------------------------------------------------- T1-8: Print.module -> Parse.parseModule


_SAMPLE_LL_MODULES = {
    "scalar_add": (
        'target datalayout = "e-p:64:64:64-i1:8:8-i8:8:8-i16:16:16-i32:32:32-i64:64:64-f32:32:32"\n'
        'target triple = "air64_v29-apple-macosx27.2.0"\n\n'
        "define void @scalar_add(float addrspace(1)* %a, float addrspace(1)* %out, i32 %gid) {\n"
        "entry:\n"
        "  %idx = zext i32 %gid to i64\n"
        "  %pa = getelementptr inbounds float, float addrspace(1)* %a, i64 %idx\n"
        "  %va = load float, float addrspace(1)* %pa, align 4\n"
        "  %sum = fadd float %va, 1.000000e+00\n"
        "  %po = getelementptr inbounds float, float addrspace(1)* %out, i64 %idx\n"
        "  store float %sum, float addrspace(1)* %po, align 4\n"
        "  ret void\n"
        "}\n\n"
        "!air.kernel = !{!0}\n"
        "!0 = !{void (float addrspace(1)*, float addrspace(1)*, i32)* @scalar_add, !1, !2}\n"
        "!1 = !{}\n"
        "!2 = !{!3, !4, !5}\n"
        '!3 = !{i32 0, !"air.buffer", !"air.location_index", i32 0, i32 1, !"air.read", '
        '!"air.address_space", i32 1, !"air.arg_type_size", i32 4, !"air.arg_type_align_size", '
        'i32 4, !"air.arg_type_name", !"float", !"air.arg_name", !"a"}\n'
        '!4 = !{i32 1, !"air.buffer", !"air.location_index", i32 1, i32 1, !"air.read_write", '
        '!"air.address_space", i32 1, !"air.arg_type_size", i32 4, !"air.arg_type_align_size", '
        'i32 4, !"air.arg_type_name", !"float", !"air.arg_name", !"out"}\n'
        '!5 = !{i32 2, !"air.thread_position_in_grid", !"air.arg_type_name", !"uint", !"air.arg_name", !"gid"}\n'
    ),
    "phi_and_tg": (
        'target datalayout = "e-p:64:64:64-i1:8:8-i8:8:8-i16:16:16-i32:32:32-i64:64:64-f32:32:32"\n'
        'target triple = "air64_v29-apple-macosx27.2.0"\n\n'
        "@tg_buf = internal addrspace(3) global [32 x i32] undef, align 4\n\n"
        "define void @phi_tg(i32 addrspace(1)* %out, i32 %tid) {\n"
        "entry:\n"
        "  %cmp = icmp ult i32 %tid, 16\n"
        "  br i1 %cmp, label %then, label %else\n"
        "then:\n"
        "  %v1 = add nsw i32 %tid, 1\n"
        "  br label %join\n"
        "else:\n"
        "  %v2 = xor i32 %tid, 7\n"
        "  br label %join\n"
        "join:\n"
        "  %val = phi i32 [ %v1, %then ], [ %v2, %else ]\n"
        "  %idx = zext i32 %tid to i64\n"
        "  %ptg = getelementptr inbounds [32 x i32], [32 x i32] addrspace(3)* @tg_buf, i64 0, i64 %idx\n"
        "  store i32 %val, i32 addrspace(3)* %ptg, align 4\n"
        "  %pout = getelementptr inbounds i32, i32 addrspace(1)* %out, i64 %idx\n"
        "  store i32 %val, i32 addrspace(1)* %pout, align 4\n"
        "  ret void\n"
        "}\n"
    ),
}


def test_ir_print_parse_module_roundtrip(tmp_path: Path):
    """`AIRLean.IR.Print.module` -> `AIRLean.IR.Parse.parseModule` structural read-back via
    `airlean-test airparse --roundtrip` succeeds on sample `.ll` modules."""
    from conftest import lean_bin

    bins = lean_bin("airparse")
    paths = []
    for name, text in _SAMPLE_LL_MODULES.items():
        p = tmp_path / f"{name}.ll"
        p.write_text(text, encoding="utf-8")
        paths.append(p)

    r = subprocess.run(
        [str(bins / "airparse"), "--roundtrip"],
        input="\n".join(str(p) for p in paths) + "\n",
        capture_output=True,
        text=True,
        timeout=60,
    )
    assert r.returncode == 0, r.stdout + r.stderr
    ok_count = r.stdout.splitlines().count("roundtrip ok")
    assert ok_count == len(paths), r.stdout


# --------------------------------------------------------------------------- T1-8: verify_ll_roundtrip


@pytest.mark.toolchain
@pytest.mark.parametrize("fast_math", [False, True], ids=["safe-math", "fast-math"])
def test_verify_ll_roundtrip_on_compiled_metal_kernel(tmp_path: Path, fast_math: bool):
    """`verify_ll_roundtrip` assembles `.ll -> .metallib`, disassembles back, verifies with
    `metal-opt -air-verify`, and confirms kernel name, `!air.kernel` ABI, and math mode match."""
    src = """#include <metal_stdlib>
using namespace metal;
kernel void rt_kernel(device const float* a [[buffer(0)]],
                      device float* out [[buffer(1)]],
                      uint gid [[thread_position_in_grid]]) {
    out[gid] = a[gid] * 2.0f + 1.0f;
}
"""
    ll = compile_metal(text=src, fast_math=fast_math, out_dir=tmp_path)
    ok, report = verify_ll_roundtrip(ll, "rt_kernel", verify_load=True)
    assert ok is True, report
    assert report["verify_air_ok"] is True
    assert report["mismatches"] == []
    assert report["orig"]["defined"] is True and report["roundtrip"]["defined"] is True
    assert report["orig"]["in_air_kernel"] is True and report["roundtrip"]["in_air_kernel"] is True
    assert report["orig"]["arg_count"] == 3 and report["roundtrip"]["arg_count"] == 3
    assert report["orig"]["args"] == report["roundtrip"]["args"]
    assert report["orig"]["math_mode"] == report["roundtrip"]["math_mode"]
    expected_flag = "air.compile.fast_math_enable" if fast_math else "air.compile.fast_math_disable"
    assert expected_flag in report["roundtrip"]["math_mode"]
