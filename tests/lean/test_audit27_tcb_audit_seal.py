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

ALLOWED_HYP_CATEGORIES = frozenset({
    "certificate-check",
    "decider-output",
    "input-contract",
    "environment",
})
FORBIDDEN_HYP_CATEGORIES = frozenset({
    "forbidden-checker-internal",
    "forbidden-restated-conclusion",
})


def _norm_ws(s: str) -> str:
    return " ".join(s.split())


def audit_statement_contracts(doc: dict, stmts: dict[str, dict]) -> list[str]:
    """Cross-check `docs/audit/statements.toml` against `STATEMENT_CONTRACT_JSON` emitted by
    `lean/StatementsAudit.lean`. Returns a list of violations (empty = clean)."""
    errs: list[str] = []
    policy = doc.get("policy") or {}
    checker_internal = set(policy.get("checker_internal_heads") or [])
    seen: set[str] = set()

    for thm in doc.get("theorem") or []:
        name = thm["name"]
        if name in seen:
            errs.append(f"{name}: listed twice in statements.toml")
            continue
        seen.add(name)

        stmt = stmts.get(name)
        if stmt is None or stmt.get("missing"):
            errs.append(f"{name}: missing from Lean StatementsAudit output")
            continue

        actual_hyps = [b for b in stmt.get("binders", []) if b.get("prop")]
        listed_hyps = thm.get("hypothesis") or []
        actual_names = [b["name"] for b in actual_hyps]
        listed_names = [h["name"] for h in listed_hyps]
        if listed_names != actual_names:
            errs.append(
                f"{name}: Prop hypotheses differ from Lean: "
                f"Lean has {actual_names}, statements.toml lists {listed_names}"
            )
            continue

        conclusion = _norm_ws(stmt.get("conclusion", ""))
        conjuncts = [_norm_ws(c) for c in stmt.get("conjuncts", [])]

        for h, b in zip(listed_hyps, actual_hyps, strict=True):
            hname = h["name"]
            cat = h.get("category", "")
            if cat in FORBIDDEN_HYP_CATEGORIES:
                errs.append(f"{name}: hypothesis {hname}: forbidden category {cat!r}")
            elif cat not in ALLOWED_HYP_CATEGORIES:
                errs.append(f"{name}: hypothesis {hname}: unknown category {cat!r}")
            if not str(h.get("source", "")).strip():
                errs.append(f"{name}: hypothesis {hname}: empty source")

            actual_ty = _norm_ws(b["type"])
            listed_ty = _norm_ws(h.get("type", ""))
            if actual_ty != listed_ty:
                errs.append(
                    f"{name}: hypothesis {hname}: type differs from Lean: "
                    f"Lean has `{actual_ty}`, statements.toml has `{listed_ty}`"
                )
            if cat == "certificate-check" and not b.get("bool_check", False):
                errs.append(
                    f"{name}: hypothesis {hname}: category 'certificate-check' requires a Boolean check `... = Bool.true`"
                )
            passthrough = bool(h.get("passthrough", False))
            if actual_ty == conclusion:
                errs.append(f"{name}: hypothesis {hname}: restates the full conclusion")
            elif len(conjuncts) > 1 and actual_ty in conjuncts and not passthrough:
                errs.append(
                    f"{name}: hypothesis {hname}: equals a conjunct of the conclusion without `passthrough = true`"
                )
            elif passthrough and not (len(conjuncts) > 1 and actual_ty in conjuncts):
                errs.append(
                    f"{name}: hypothesis {hname}: marked `passthrough = true` but is not a conjunct of a multi-conjunct conclusion"
                )
            head = b.get("head")
            if head is not None and head in checker_internal:
                errs.append(
                    f"{name}: hypothesis {hname}: headed by checker-internal constant `{head}` (policy.checker_internal_heads)"
                )
    return errs


def test_statements_audit_passes_and_matches_toml():
    """`cd lean && lake env lean StatementsAudit.lean` verifies all headline theorems, 6 codegen-hook
    extensions, `Cmd.*` constants, and exact per-theorem `Prop` hypothesis contracts in
    `docs/audit/statements.toml`."""
    toml_path = REPO / "docs" / "audit" / "statements.toml"
    lean_path = REPO / "lean" / "StatementsAudit.lean"
    axiom_path = REPO / "lean" / "AxiomAudit.lean"
    assert toml_path.is_file(), f"missing {toml_path}"
    assert lean_path.is_file(), f"missing {lean_path}"
    assert axiom_path.is_file(), f"missing {axiom_path}"

    # Verify both AxiomAudit.lean and StatementsAudit.lean inspect all 6 codegen-hook extensions.
    for path in (axiom_path, lean_path):
        src = path.read_text(encoding="utf-8")
        for ext in (
            "Lean.exportAttr.ext",
            "Lean.regularInitAttr.ext",
            "Lean.builtinInitAttr.ext",
            "Lean.Compiler.LCNF.passManagerExt",
            "Lean.Compiler.LCNF.Simp.ConstantFold.folderExt",
            "Lean.Compiler.LCNF.postponedCompileDeclsExt",
        ):
            assert ext in src, f"{path.name} missing codegen-hook audit for {ext}"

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

    policy_line = next(
        (ln[len("STATEMENT_POLICY_JSON: "):] for ln in r.stdout.splitlines() if ln.startswith("STATEMENT_POLICY_JSON: ")),
        None,
    )
    assert policy_line is not None, "missing STATEMENT_POLICY_JSON line in StatementsAudit output"
    lean_policy = json.loads(policy_line)
    toml_heads = doc.get("policy", {}).get("checker_internal_heads", [])
    assert toml_heads, "policy.checker_internal_heads must be non-empty in statements.toml"
    assert sorted(toml_heads) == sorted(lean_policy["checker_internal_heads"]), (
        f"checker_internal_heads drift: toml={toml_heads} vs lean={lean_policy['checker_internal_heads']}"
    )

    stmts: dict[str, dict] = {}
    for ln in r.stdout.splitlines():
        if ln.startswith("STATEMENT_CONTRACT_JSON: "):
            obj = json.loads(ln[len("STATEMENT_CONTRACT_JSON: "):])
            stmts[obj["name"]] = obj
    assert len(stmts) == len(lean_theorems), (
        f"expected {len(lean_theorems)} STATEMENT_CONTRACT_JSON lines, got {len(stmts)}"
    )

    errs = audit_statement_contracts(doc, stmts)
    assert errs == [], "Statement contract violations:\n" + "\n".join(errs[:25])


def test_statement_contract_auditor_rejects_violations():
    """Unit-test `audit_statement_contracts` against every contract violation class."""
    base_stmt = {
        "name": "AIRLean.Demo.thm",
        "binders": [
            {"name": "x", "binder": "explicit", "prop": False, "bool_check": False, "head": "Nat", "type": "Nat"},
            {"name": "hpre", "binder": "explicit", "prop": True, "bool_check": False, "head": "AIRLean.Demo.Pre", "type": "AIRLean.Demo.Pre  x"},
            {"name": "hok", "binder": "explicit", "prop": True, "bool_check": True, "head": "Eq", "type": "AIRLean.Demo.ok x = Bool.true"},
        ],
        "conclusion": "AIRLean.Demo.Safe x ∧ AIRLean.Demo.Done x",
        "conjuncts": ["AIRLean.Demo.Safe x", "AIRLean.Demo.Done x"],
    }
    base_doc = {
        "policy": {"checker_internal_heads": ["AIRLean.Demo.Safe"]},
        "theorem": [
            {
                "name": "AIRLean.Demo.thm",
                "hypothesis": [
                    {"name": "hpre", "category": "input-contract", "source": "caller", "type": "AIRLean.Demo.Pre x"},
                    {"name": "hok", "category": "certificate-check", "source": "cert", "type": "AIRLean.Demo.ok x = Bool.true"},
                ],
            }
        ],
    }

    # 1. Exact match (whitespace-insensitive) passes.
    assert audit_statement_contracts(base_doc, {"AIRLean.Demo.thm": base_stmt}) == []

    # 2. Type drift rejected.
    bad_type = json.loads(json.dumps(base_doc))
    bad_type["theorem"][0]["hypothesis"][0]["type"] = "AIRLean.Demo.Pre y"
    assert any("type differs" in e for e in audit_statement_contracts(bad_type, {"AIRLean.Demo.thm": base_stmt}))

    # 3. Missing or reordered hypothesis rejected.
    bad_order = json.loads(json.dumps(base_doc))
    bad_order["theorem"][0]["hypothesis"].reverse()
    assert any("Prop hypotheses differ" in e for e in audit_statement_contracts(bad_order, {"AIRLean.Demo.thm": base_stmt}))

    # 4. Forbidden & unknown categories rejected.
    for cat, needle in [("forbidden-checker-internal", "forbidden category"), ("trusted", "unknown category")]:
        bad_cat = json.loads(json.dumps(base_doc))
        bad_cat["theorem"][0]["hypothesis"][0]["category"] = cat
        assert any(needle in e for e in audit_statement_contracts(bad_cat, {"AIRLean.Demo.thm": base_stmt}))

    # 5. Non-boolean certificate-check rejected.
    non_bool_stmt = json.loads(json.dumps(base_stmt))
    non_bool_stmt["binders"][2]["bool_check"] = False
    assert any("Boolean check" in e for e in audit_statement_contracts(base_doc, {"AIRLean.Demo.thm": non_bool_stmt}))

    # 6. Restated full conclusion rejected.
    restate_stmt = json.loads(json.dumps(base_stmt))
    restate_stmt["binders"][1]["type"] = base_stmt["conclusion"]
    restate_doc = json.loads(json.dumps(base_doc))
    restate_doc["theorem"][0]["hypothesis"][0]["type"] = base_stmt["conclusion"]
    assert any("restates the full conclusion" in e for e in audit_statement_contracts(restate_doc, {"AIRLean.Demo.thm": restate_stmt}))

    # 7. Single-conjunct passthrough requires explicit `passthrough = true`, and false `passthrough` fails.
    conj_stmt = json.loads(json.dumps(base_stmt))
    conj_stmt["binders"][1]["type"] = "AIRLean.Demo.Done x"
    conj_stmt["binders"][1]["head"] = "AIRLean.Demo.Done"
    conj_doc = json.loads(json.dumps(base_doc))
    conj_doc["theorem"][0]["hypothesis"][0]["type"] = "AIRLean.Demo.Done x"
    assert any("passthrough" in e for e in audit_statement_contracts(conj_doc, {"AIRLean.Demo.thm": conj_stmt}))
    conj_doc["theorem"][0]["hypothesis"][0]["passthrough"] = True
    assert audit_statement_contracts(conj_doc, {"AIRLean.Demo.thm": conj_stmt}) == []

    false_pt = json.loads(json.dumps(base_doc))
    false_pt["theorem"][0]["hypothesis"][0]["passthrough"] = True
    assert any("not a conjunct" in e for e in audit_statement_contracts(false_pt, {"AIRLean.Demo.thm": base_stmt}))

    # 8. Checker-internal head rejected regardless of listed category.
    bad_head = json.loads(json.dumps(base_stmt))
    bad_head["binders"][1]["head"] = "AIRLean.Demo.Safe"
    assert any("checker-internal" in e for e in audit_statement_contracts(base_doc, {"AIRLean.Demo.thm": bad_head}))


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
