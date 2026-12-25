"""Verification suite for LeanCore-6 pure-Lean modules:
- `lean/AIRLean/Engine/InitGen.lean`
- `lean/AIRLean/Engine/MutateCore.lean`
- `lean/AIRLean/Engine/CacheKey.lean`
- `lean/AIRLean/Engine/CliFormat.lean`
- `lean/Cmd/UtilCmd.lean`

Checks compilation, `scripts/lean_forbidden.py`, zero `partial def`, `#print axioms`
(standard 3 axioms only), `#eval` outputs for all 4 Engine modules, and all 11
JSON-RPC operations in `UtilCmd`.
"""

from __future__ import annotations

import hashlib
import json
import os
import re
import subprocess
import sys
from pathlib import Path

import pytest

ROOT = Path(__file__).resolve().parents[2]
LEAN_DIR = ROOT / "lean"
STANDARD_AXIOMS = frozenset({"propext", "Classical.choice", "Quot.sound"})

NEW_LEAN_FILES = (
    "AIRLean/Engine/InitGen.lean",
    "AIRLean/Engine/MutateCore.lean",
    "AIRLean/Engine/CacheKey.lean",
    "AIRLean/Engine/CliFormat.lean",
    "Cmd/UtilCmd.lean",
)

HEADLINE_THEOREMS = (
    "AIRLean.Engine.InitGen.detectProject_deterministic",
    "AIRLean.Engine.InitGen.renderAirleanToml_nonempty",
    "AIRLean.Engine.InitGen.renderCiYaml_nonempty",
    "AIRLean.Engine.MutateCore.classifyMutant_buildError_never_killed",
    "AIRLean.Engine.MutateCore.classifyMutant_refuted_is_killed",
    "AIRLean.Engine.MutateCore.generateMutants_deterministic",
    "AIRLean.Engine.CacheKey.cacheKey_deterministic",
    "AIRLean.Engine.CacheKey.evictPlan_respects_budget",
    "AIRLean.Engine.CacheKey.evictPlan_preserves_pinned",
    "AIRLean.Engine.CliFormat.sanitizeInline_no_esc_or_newline",
    "AIRLean.Engine.CliFormat.sizeText_nonempty",
    "AIRLean.Engine.CliFormat.demangle_plain_id",
)

UTILCMD_OPS = (
    "ping",
    "init_detect",
    "init_toml",
    "init_ci",
    "mutate_gen",
    "mutate_classify",
    "cache_key",
    "cache_evict_plan",
    "demangle",
    "format_summary",
    "sanitize_text",
)

pytestmark = pytest.mark.lean


def _lean_env() -> dict[str, str]:
    env = dict(os.environ)
    extra = f"{Path.home() / '.elan' / 'bin'}:/opt/homebrew/bin:/usr/local/bin"
    env["PATH"] = f"{extra}:{env.get('PATH', '')}"
    return env


def _run_lean_stdin(code: str, *, timeout: int = 120) -> str:
    res = subprocess.run(
        ["lake", "env", "lean", "--stdin"],
        input=code,
        cwd=LEAN_DIR,
        env=_lean_env(),
        capture_output=True,
        text=True,
        timeout=timeout,
    )
    assert res.returncode == 0, f"lean --stdin failed (rc={res.returncode}):\nSTDOUT:\n{res.stdout}\nSTDERR:\n{res.stderr}"
    return res.stdout


@pytest.fixture(scope="module", autouse=True)
def _build_engine_oleans() -> None:
    """Ensure `.olean` files for the 5 new modules are built before `#eval` / `#print axioms`."""
    if all(
        (LEAN_DIR / ".lake" / "build" / "lib" / "lean" / Path(rel).with_suffix(".olean")).is_file()
        for rel in NEW_LEAN_FILES
    ):
        return
    res = subprocess.run(
        [
            "lake",
            "build",
            "AIRLean.Engine.InitGen",
            "AIRLean.Engine.MutateCore",
            "AIRLean.Engine.CacheKey",
            "AIRLean.Engine.CliFormat",
            "Cmd.UtilCmd",
        ],
        cwd=LEAN_DIR,
        env=_lean_env(),
        capture_output=True,
        text=True,
        timeout=180,
    )
    assert res.returncode == 0, f"lake build failed:\n{res.stdout}\n{res.stderr}"


def test_lean_forbidden_clean() -> None:
    sys.path.insert(0, str(ROOT / "scripts"))
    try:
        import lean_forbidden  # type: ignore[import-not-found]
        for rel in NEW_LEAN_FILES:
            src = (LEAN_DIR / rel).read_text(encoding="utf-8")
            bad = lean_forbidden._scan_text(lean_forbidden.strip(src), Path(rel))
            assert not bad, f"forbidden constructs in {rel}: {bad}"
    finally:
        sys.path.pop(0)


def test_zero_partial_defs() -> None:
    partial_re = re.compile(r"^\s*(?:private\s+|protected\s+)?partial\s+def\b", re.MULTILINE)
    for rel in NEW_LEAN_FILES:
        src = (LEAN_DIR / rel).read_text(encoding="utf-8")
        assert not partial_re.search(src), f"found `partial def` in {rel}"


def test_all_five_lean_files_compile() -> None:
    for rel in NEW_LEAN_FILES:
        olean = LEAN_DIR / ".lake" / "build" / "lib" / "lean" / Path(rel).with_suffix(".olean")
        if olean.is_file():
            continue
        res = subprocess.run(
            ["lake", "env", "lean", rel],
            cwd=LEAN_DIR,
            env=_lean_env(),
            capture_output=True,
            text=True,
            timeout=120,
        )
        assert res.returncode == 0, f"`lake env lean {rel}` failed:\n{res.stdout}\n{res.stderr}"


def test_headline_theorems_standard_axioms_only() -> None:
    lines = [
        "import AIRLean.Engine.InitGen",
        "import AIRLean.Engine.MutateCore",
        "import AIRLean.Engine.CacheKey",
        "import AIRLean.Engine.CliFormat",
        *(f"#print axioms {thm}" for thm in HEADLINE_THEOREMS),
    ]
    out = _run_lean_stdin("\n".join(lines) + "\n")
    for thm in HEADLINE_THEOREMS:
        m_none = re.search(rf"'{re.escape(thm)}' does not depend on any axioms", out)
        m_deps = re.search(rf"'{re.escape(thm)}' depends on axioms: \[([^\]]*)\]", out)
        assert m_none or m_deps, f"missing axiom report for {thm} in:\n{out}"
        if m_deps:
            used = {a.strip() for a in m_deps.group(1).split(",") if a.strip()}
            disallowed = used - STANDARD_AXIOMS
            assert not disallowed, f"{thm} uses disallowed axioms: {disallowed}"


def test_eval_initgen() -> None:
    code = """
import AIRLean.Engine.InitGen
open AIRLean.Engine.InitGen

#eval (detectProject { files := ["pyproject.toml", "train.py"], dependencies := ["mlx>=0.20", "pytest"] }).toString
#eval (detectProject { files := ["requirements.txt"], dependencies := ["torch==2.6.0"] }).toString
#eval (detectProject { files := ["CMakeLists.txt", "ggml-metal.metal"], dependencies := [] }).toString
#eval (detectProject { files := ["kernels/matmul.metal"], dependencies := [] }).toString
#eval (detectProject { files := ["README.md"], dependencies := [] }).toString
#eval renderAirleanToml (detectProjectInfo { files := ["pyproject.toml"], dependencies := ["mlx"] })
#eval renderCiYaml (detectProjectInfo { files := ["kernels/matmul.metal"], dependencies := [] })
"""
    out = _run_lean_stdin(code)
    assert '"mlx"' in out
    assert '"pytorch"' in out
    assert '"llama_cpp"' in out
    assert '"metal_standalone"' in out
    assert '"generic"' in out
    assert 'fail-on = \\"confirmed,definite\\"' in out
    assert "AIRLean Metal GPU Check" in out
    assert "runs-on: macos-26" in out


def test_eval_mutatecore() -> None:
    code = r"""
import AIRLean.Engine.MutateCore
open AIRLean.Engine.MutateCore

def sampleAir : String :=
  "define void @vec_add(ptr %a, ptr %b, i32 %n) {\n" ++
  "  %cmp = icmp slt i32 0, %n\n" ++
  "  br i1 %cmp, label %body, label %exit\n" ++
  "body:\n" ++
  "  %idx = add nsw i32 %n, 1\n" ++
  "  %ptr = getelementptr inbounds float, ptr %a, i32 %idx\n" ++
  "  %sum = fadd float 1.0, 2.0\n" ++
  "  store float %sum, ptr %ptr\n" ++
  "  call void @air.wg.barrier(i32 2, i32 1)\n" ++
  "  ret void\n" ++
  "exit:\n" ++
  "  ret void\n" ++
  "}\n"

#eval (generateMutants sampleAir (some "vec_add") none).map (fun m => m.kind.toString)
#eval (classifyMutant { status := .refuted, hasBuildError := true }).toString
#eval (classifyMutant { status := .syntaxError, hasProofRefutation := true }).toString
#eval (classifyMutant { status := .refuted }).toString
#eval (classifyMutant { status := .counterexample }).toString
#eval (classifyMutant { status := .proved }).toString
"""
    out = _run_lean_stdin(code)
    for kind in (
        "remove-barrier",
        "flip-lt-to-le",
        "off-by-one-gep",
        "flip-nuw-nsw",
        "flip-fadd-to-fsub",
        "zero-store-value",
        "remove-guard",
    ):
        assert f'"{kind}"' in out, f"expected mutant kind {kind} in:\n{out}"
    lines = [line.strip() for line in out.strip().splitlines()]
    assert lines[-5:] == [
        '"invalid_mutant"',
        '"invalid_mutant"',
        '"killed_proof"',
        '"killed_concrete"',
        '"survived"',
    ]


def test_eval_cachekey() -> None:
    code = r"""
import Lean.Data.Json
import AIRLean.Engine.CacheKey
open Lean
open AIRLean.Engine.CacheKey

def inp1 : CacheKeyInput :=
  { schemaVersion := 1
  , kernelName := "matmul_f16"
  , airSha256 := "deadbeef"
  , launchParams := [("tg", "32,1,1"), ("grid", "128,1,1")]
  , flags := [("AIRLEAN_OUT", "/tmp/x"), ("symb", "true")]
  }

def inp2 : CacheKeyInput :=
  { schemaVersion := 1
  , kernelName := "matmul_f16"
  , airSha256 := "deadbeef"
  , launchParams := [("grid", "128,1,1"), ("tg", "32,1,1")]
  , flags := [("symb", "true"), ("AIRLEAN_CACHE_MODE", "update")]
  }

def planOut : EvictPlan :=
  planEviction
    { maxBytes := 250, maxAgeDays := 7, nowSec := 1000000 }
    [ { key := "pinned_old", sizeBytes := 100, lastAccessSec := 10, pinned := true }
    , { key := "expired_k", sizeBytes := 80, lastAccessSec := 100, pinned := false }
    , { key := "lru_oldest", sizeBytes := 100, lastAccessSec := 900000, pinned := false }
    , { key := "recent_k", sizeBytes := 120, lastAccessSec := 999000, pinned := false }
    ]

#eval IO.println (Json.mkObj
  [ ("key1", .str (cacheKey inp1))
  , ("key2", .str (cacheKey inp2))
  , ("payload1", .str (canonicalPayload inp1))
  , ("evict", .arr (planOut.evict.map (fun e => Json.str e.key)).toArray)
  , ("keep", .arr (planOut.keep.map (fun e => Json.str e.key)).toArray)
  , ("freed", .num planOut.freedBytes)
  , ("remaining", .num planOut.remainingBytes)
  ]).compress
"""
    out = _run_lean_stdin(code).strip()
    data = json.loads(out)
    assert data["key1"] == data["key2"]
    assert len(data["key1"]) == 64
    expected_sha = hashlib.sha256(data["payload1"].encode("utf-8")).hexdigest()
    assert data["key1"] == expected_sha
    assert data["evict"] == ["expired_k", "lru_oldest"]
    assert data["keep"] == ["pinned_old", "recent_k"]
    assert data["freed"] == 180
    assert data["remaining"] == 220


def test_eval_cliformat() -> None:
    code = r"""
import Lean.Data.Json
import AIRLean.Engine.CliFormat
open Lean
open AIRLean.Engine.CliFormat

#eval IO.println (Json.mkObj
  [ ("plain", .str (demangle "gemm_kernel"))
  , ("nested", .str (demangle "_ZN3mlx4core6matmulIfEEv"))
  , ("local_static", .str (demangleText "race on _ZZ4mainE3buf in threadgroup"))
  , ("sanitized", .str (sanitizeInline ("bad\x1b[31m\nline\r" ++ String.singleton (Char.ofNat 0x202E))))
  , ("block", .str (sanitizeBlock "a\r\nb\x1bc" "| "))
  , ("sz_b", .str (sizeText 512))
  , ("sz_kib", .str (sizeText 1536))
  , ("sz_mib", .str (sizeText (2 * 1024 * 1024)))
  , ("sz_gib", .str (sizeText (3 * 1024 * 1024 * 1024)))
  , ("summary_clean", .str (summaryLine 5 5 0 0 false))
  , ("summary_sus", .str (summaryLine 4 6 5 2 false))
  , ("envelope", buildFindingsV1 { airleanVersion := "1.2.1", cwd := "/repo", exitCode := 0, docs := "docs/findings.md" })
  ]).compress
"""
    out = _run_lean_stdin(code).strip()
    data = json.loads(out)
    assert data["plain"] == "gemm_kernel"
    assert data["nested"] == "mlx::core::matmul<float>"
    assert data["local_static"] == "race on 'buf' in threadgroup"
    assert "\x1b" not in data["sanitized"]
    assert "\n" not in data["sanitized"]
    assert "\r" not in data["sanitized"]
    assert "\\x1b" in data["sanitized"]
    assert "\\u202e" in data["sanitized"]
    assert data["block"] == "| a\n| b\\x1bc"
    assert data["sz_b"] == "512 B"
    assert data["sz_kib"] == "1.5 KiB"
    assert data["sz_mib"] == "2.0 MiB"
    assert data["sz_gib"] == "3.0 GiB"
    assert data["summary_clean"] == "no findings in 5 of 5 launches"
    assert data["summary_sus"] == (
        "no CONFIRMED/DEFINITE findings in 4 of 6 launches (5 SUSPECT in 2 groups, shown with --all)"
    )
    assert data["envelope"]["schema"] == "airlean-findings"
    assert data["envelope"]["schema_version"] == 1


def test_eval_utilcmd_all_11_ops() -> None:
    reqs = [
        {"op": "ping"},
        {"op": "init_detect", "files": ["pyproject.toml"], "dependencies": ["mlx"]},
        {"op": "init_toml", "project_type": "pytorch"},
        {"op": "init_ci", "project_type": "llama_cpp"},
        {"op": "mutate_gen", "source": "  if (gid < n) return;\n  threadgroup_barrier(mem_flags::mem_threadgroup);\n"},
        {"op": "mutate_classify", "status": "refuted", "has_build_error": True, "reason": "clang failed"},
        {
            "op": "cache_key",
            "schema_version": 1,
            "kernel_name": "k0",
            "air_sha256": "abc123",
            "launch_params": {"grid": "8,1,1"},
            "flags": {"symb": "false"},
        },
        {
            "op": "cache_evict_plan",
            "max_bytes": 100,
            "entries": [
                {"key": "a", "size_bytes": 60, "last_access_sec": 10, "pinned": False},
                {"key": "b", "size_bytes": 60, "last_access_sec": 20, "pinned": True},
            ],
        },
        {"op": "demangle", "symbol": "_ZN5metal6kernelE"},
        {
            "op": "format_summary",
            "full_launches": 3,
            "total_launches": 4,
            "suspect_count": 2,
            "suspect_groups": 1,
            "size_bytes": 2048,
        },
        {"op": "sanitize_text", "text": "hello\x1b[0m\nworld", "markdown": True},
    ]
    eval_lines = [
        "import Lean.Data.Json",
        "import Cmd.UtilCmd",
        "open Lean",
        "open AIRLean.Cmd.UtilCmd",
    ]
    for req in reqs:
        payload = json.dumps(req)
        escaped = payload.replace("\\", "\\\\").replace('"', '\\"')
        eval_lines.append(
            f'#eval IO.println (match Json.parse "{escaped}" with '
            f"| .ok j => (handleRequestPure j).compress "
            f'| .error e => e)'
        )
    out = _run_lean_stdin("\n".join(eval_lines) + "\n")
    responses = [json.loads(line) for line in out.strip().splitlines()]
    assert len(responses) == len(UTILCMD_OPS)
    for op, resp in zip(UTILCMD_OPS, responses, strict=True):
        assert resp.get("ok") is True, f"op {op} failed: {resp}"
    assert responses[0]["pong"] is True
    assert tuple(responses[0]["ops"]) == UTILCMD_OPS
    assert responses[1]["project_type"] == "mlx"
    assert "fail-on" in responses[2]["toml"]
    assert "runs-on: macos-26" in responses[3]["yaml"]
    assert responses[4]["count"] >= 2
    assert responses[5]["classification"] == "invalid_mutant"
    assert responses[5]["killed"] is False
    assert len(responses[6]["cache_key"]) == 64
    assert responses[7]["evict_keys"] == ["a"]
    assert responses[7]["keep_keys"] == ["b"]
    assert responses[8]["demangled"] == "metal::kernel"
    assert responses[9]["size_text"] == "2.0 KiB"
    assert "\x1b" not in responses[10]["sanitized"]
    assert "\n" not in responses[10]["sanitized"]
