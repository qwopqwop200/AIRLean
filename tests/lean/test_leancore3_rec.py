"""LeanCore-3 tests: Pure-Lean Recording Validator, Query/Info, Stream Tracker & Redaction Engine.

Verifies:
- `lean/AIRLean/Rec/Validate.lean`
- `lean/AIRLean/Rec/Info.lean`
- `lean/AIRLean/Rec/Redact.lean`
- `lean/Cmd/RecCmd.lean`

Covers compilation, `lean_forbidden.py` cleanliness, zero `partial def`, `#print axioms`
standard-3-axiom audit on all headline theorems, and `#eval` behavioral suites for
valid/corrupted recordings, kernel census/filtering, stream segment tracking, sensitive
path/env/payload leak redaction, and all 8 `RecCmd` JSON-RPC operations.
"""
from __future__ import annotations

import json
import os
import re
import subprocess
import sys
from pathlib import Path

import pytest

REPO_ROOT = Path(__file__).resolve().parents[2]
LEAN_DIR = REPO_ROOT / "lean"
STANDARD_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

LEAN_REL_FILES = (
    "AIRLean/Rec/Validate.lean",
    "AIRLean/Rec/Info.lean",
    "AIRLean/Rec/Redact.lean",
    "Cmd/RecCmd.lean",
)

LEAN_MODULES = (
    "AIRLean.Rec.Validate",
    "AIRLean.Rec.Info",
    "AIRLean.Rec.Redact",
    "Cmd.RecCmd",
)

HEADLINE_THEOREMS = (
    # Validate.lean
    "AIRLean.Rec.Validate.validateRecords_empty_ok",
    "AIRLean.Rec.Validate.validateRecords_strict_seq_gap_detected",
    "AIRLean.Rec.Validate.validateRecords_duplicate_seq_detected",
    "AIRLean.Rec.Validate.validateRecords_valid_has_no_errors",
    # Info.lean
    "AIRLean.Rec.Info.kernelCensus_sum_eq_launches",
    "AIRLean.Rec.Info.streamTracker_no_double_process",
    "AIRLean.Rec.Info.filterDispatches_subset",
    # Redact.lean
    "AIRLean.Rec.Redact.redactPath_removes_users_prefix",
    "AIRLean.Rec.Redact.isSensitiveEnvKey_catches_secret_token",
    "AIRLean.Rec.Redact.redactEnv_drops_all_sensitive",
    "AIRLean.Rec.Redact.redact_idempotent",
)

_BUILT = False


def _lean_env() -> dict[str, str]:
    env = dict(os.environ)
    extra = f"{Path.home() / '.elan' / 'bin'}:/opt/homebrew/bin:/usr/local/bin"
    env["PATH"] = f"{extra}:{env.get('PATH', '')}"
    return env


def _ensure_built() -> None:
    global _BUILT
    if _BUILT:
        return
    if all(
        (LEAN_DIR / ".lake" / "build" / "lib" / "lean" / Path(rel).with_suffix(".olean")).is_file()
        for rel in LEAN_REL_FILES
    ):
        _BUILT = True
        return
    proc = subprocess.run(
        ["lake", "build", *LEAN_MODULES],
        cwd=LEAN_DIR,
        env=_lean_env(),
        capture_output=True,
        text=True,
        timeout=300,
        check=False,
    )
    assert proc.returncode == 0, proc.stdout + "\n" + proc.stderr
    _BUILT = True


def _run_lean_stdin(code: str, *, timeout: int = 180) -> str:
    _ensure_built()
    proc = subprocess.run(
        ["lake", "env", "lean", "--stdin"],
        input=code + "\n",
        cwd=LEAN_DIR,
        env=_lean_env(),
        capture_output=True,
        text=True,
        timeout=timeout,
        check=False,
    )
    assert proc.returncode == 0, f"Lean stdin failed:\n{proc.stdout}\n{proc.stderr}"
    return proc.stdout


def _parse_print_axioms(output: str) -> dict[str, set[str]]:
    result: dict[str, set[str]] = {}
    no_ax = re.compile(r"^'([^']+)' does not depend on any axioms$")
    has_ax = re.compile(r"^'([^']+)' depends on axioms: \[(.*)\]$", re.DOTALL)
    records: list[str] = []
    for line in output.splitlines():
        if line.startswith("'"):
            records.append(line.strip())
        elif records and line.strip():
            records[-1] += " " + line.strip()
    for rec in records:
        m0 = no_ax.match(rec)
        if m0:
            result[m0.group(1)] = set()
            continue
        m1 = has_ax.match(rec)
        if m1:
            result[m1.group(1)] = {a.strip() for a in m1.group(2).split(",") if a.strip()}
    return result


def _lean_str_literal(s: str) -> str:
    return json.dumps(s)


def _strip_lean_comments_and_strings(src: str) -> str:
    sys.path.insert(0, str(REPO_ROOT / "scripts"))
    try:
        import lean_forbidden  # type: ignore[import-not-found]
        return lean_forbidden.strip(src)
    finally:
        sys.path.pop(0)


@pytest.mark.lean
def test_leancore3_modules_compile_zero_partial_and_forbidden_clean():
    """All 4 new Lean files compile cleanly, contain zero `partial def`, and pass `lean_forbidden.py`."""
    _ensure_built()
    sys.path.insert(0, str(REPO_ROOT / "scripts"))
    try:
        import lean_forbidden  # type: ignore[import-not-found]
        for rel in LEAN_REL_FILES:
            olean = LEAN_DIR / ".lake" / "build" / "lib" / "lean" / Path(rel).with_suffix(".olean")
            assert olean.is_file(), f"missing compiled .olean for {rel}"
            src = (LEAN_DIR / rel).read_text(encoding="utf-8")
            code = lean_forbidden.strip(src)
            assert not re.search(r"\bpartial\s+def\b", code), f"`partial def` found in {rel}"
            bad = lean_forbidden._scan_text(code, Path(rel))
            assert not bad, f"forbidden constructs in {rel}: {bad}"
    finally:
        sys.path.pop(0)


@pytest.mark.lean
def test_leancore3_headline_theorems_standard_three_axioms_only():
    """Every headline theorem across Validate, Info, and Redact uses only the standard 3 axioms."""
    snippet = "\n".join(
        [
            "import AIRLean.Rec.Validate",
            "import AIRLean.Rec.Info",
            "import AIRLean.Rec.Redact",
            *[f"#print axioms {thm}" for thm in HEADLINE_THEOREMS],
        ]
    )
    stdout = _run_lean_stdin(snippet)
    parsed = _parse_print_axioms(stdout)
    for thm in HEADLINE_THEOREMS:
        assert thm in parsed, f"missing `#print axioms` output for {thm}:\n{stdout}"
        extra = parsed[thm] - STANDARD_AXIOMS
        assert not extra, f"{thm} depends on non-standard axioms: {extra}"


@pytest.mark.lean
def test_validate_behavioral_suite_valid_and_corrupted_recordings():
    """Behavioral `#eval` checks for valid, truncated, gapped, duplicated, and corrupted recordings."""
    valid_disp = "\n".join([
        json.dumps({
            "fmt": 2, "pid": 100, "epoch": 1, "seq": 0, "kernel": "gemm_f16",
            "dispatch_kind": "threadgroups", "library_kind": "metallib",
            "grid": [8, 8, 1], "threads_per_threadgroup": [16, 16, 1],
            "buffers": [
                {"index": 0, "length": 16, "offset": 0, "alloc_length": 32,
                 "buffer_id": "0x1000", "data_valid": True, "data": "AAAAAAAAAAAAAAAAAAAAAA=="},
                {"index": 1, "length": 64, "offset": 16, "alloc_length": 128,
                 "buffer_id": "0x2000", "data_valid": True,
                 "blob": {"id": "0123456789abcdef0123456789abcdef", "start": 0, "len": 128}},
            ],
            "bytes_args": [{"index": 2, "data": "AAAAAAAAAAA="}],
            "pointer_fixups": [{"in": "bytes", "index": 2, "offset": 0, "target": "0x1000", "target_offset": 0}],
        }),
        json.dumps({
            "fmt": 2, "pid": 100, "epoch": 1, "seq": 1, "kernel": "softmax_f16",
            "dispatch_kind": "threads", "library_kind": "source",
            "grid": [256, 1, 1], "threads_per_threadgroup": [64, 1, 1],
            "buffers": [],
        }),
    ])

    gap_disp = "\n".join([
        json.dumps({"fmt": 2, "pid": 7, "epoch": 1, "seq": 0, "kernel": "k0",
                    "grid": [1, 1, 1], "threads_per_threadgroup": [1, 1, 1]}),
        json.dumps({"fmt": 2, "pid": 7, "epoch": 1, "seq": 3, "kernel": "k3",
                    "grid": [1, 1, 1], "threads_per_threadgroup": [1, 1, 1]}),
    ])

    dup_disp = "\n".join([
        json.dumps({"fmt": 2, "pid": 7, "epoch": 1, "seq": 0, "kernel": "k0",
                    "grid": [1, 1, 1], "threads_per_threadgroup": [1, 1, 1]}),
        json.dumps({"fmt": 2, "pid": 7, "epoch": 1, "seq": 0, "kernel": "k0_dup",
                    "grid": [1, 1, 1], "threads_per_threadgroup": [1, 1, 1]}),
    ])

    torn_disp = "\n".join([
        json.dumps({"fmt": 2, "pid": 7, "epoch": 1, "seq": 0, "kernel": "k0",
                    "grid": [1, 1, 1], "threads_per_threadgroup": [1, 1, 1]}),
        '{"fmt": 2, "pid": 7, "seq": 1, "kernel": "trun',
    ])

    mid_corrupt = "\n".join([
        '{"broken_mid_line": ',
        json.dumps({"fmt": 2, "pid": 7, "epoch": 1, "seq": 0, "kernel": "k0",
                    "grid": [1, 1, 1], "threads_per_threadgroup": [1, 1, 1]}),
    ])

    bad_binding_and_schema = json.dumps({
        "fmt": 9, "pid": 7, "epoch": 1, "seq": 0, "kernel": "k_bad",
        "dispatch_kind": "warp_magic", "grid": [1, 1],
        "threads_per_threadgroup": [1, 1, 1],
        "buffers": [
            {"index": 0, "length": 100, "offset": 50, "alloc_length": 120,
             "data": "not!base64", "blob": {"id": "BAD_HEX", "start": 0, "len": 10}},
            {"index": 0, "length": 8, "offset": 0, "alloc_length": 8},
        ],
    })

    bad_meta = "\n".join([
        json.dumps({"phase": "start", "format": "airlean-recording", "format_version": "9.1",
                    "requires": ["snapshot-validity", "future-feature"]}),
        json.dumps({"phase": "extent", "buffer": "0x1", "nbytes": 16, "seq_lo": 5, "seq_hi": 2}),
    ])

    code = f"""
import AIRLean.Rec.Validate
open AIRLean.Rec.Validate

#eval (validateJsonl {_lean_str_literal(valid_disp)} .dispatch).toJson.compress
#eval (validateJsonl {_lean_str_literal(gap_disp)} .dispatch).toJson.compress
#eval (validateJsonl {_lean_str_literal(dup_disp)} .dispatch).toJson.compress
#eval (validateJsonl {_lean_str_literal(torn_disp)} .dispatch).toJson.compress
#eval (validateJsonl {_lean_str_literal(mid_corrupt)} .dispatch).toJson.compress
#eval (validateJsonl {_lean_str_literal(bad_binding_and_schema)} .dispatch).toJson.compress
#eval (validateJsonl {_lean_str_literal(bad_meta)} .metaRec).toJson.compress
"""
    stdout = _run_lean_stdin(code)
    results = [json.loads(json.loads(line)) for line in stdout.strip().splitlines()]
    r_valid, r_gap, r_dup, r_torn, r_mid, r_bad, r_meta = results

    assert r_valid["valid"] is True and r_valid["clean"] is True and r_valid["exit_code"] == 0
    assert r_gap["valid"] is True and r_gap["clean"] is False and r_gap["exit_code"] == 3
    assert any(g["kind"] == "seq_gap" for g in r_gap["gaps"])

    assert r_dup["valid"] is False and r_dup["exit_code"] == 4
    assert any(e["kind"] == "duplicate_seq" for e in r_dup["errors"])

    assert r_torn["valid"] is True and r_torn["clean"] is False and r_torn["exit_code"] == 3
    assert any(g["kind"] == "truncated_trailing_line" for g in r_torn["gaps"])

    assert r_mid["valid"] is False and r_mid["exit_code"] == 4
    assert any(e["kind"] == "invalid_json" for e in r_mid["errors"])

    assert r_bad["valid"] is False and r_bad["exit_code"] == 4
    bad_kinds = {e["kind"] for e in r_bad["errors"]}
    assert "invalid_schema_version" in bad_kinds
    assert "invalid_binding" in bad_kinds
    assert "invalid_field" in bad_kinds

    assert r_meta["valid"] is False and r_meta["exit_code"] == 4
    meta_kinds = {e["kind"] for e in r_meta["errors"]}
    assert "invalid_schema_version" in meta_kinds
    assert "unsupported_feature" in meta_kinds
    assert "invalid_field" in meta_kinds


@pytest.mark.lean
def test_info_filter_and_stream_tracker_behavioral_suite():
    """Behavioral `#eval` checks for `rec info`, `kernelCensus`, `filterDispatches`, and `planStreamPoll`."""
    disp_jsonl = "\n".join([
        json.dumps({"fmt": 2, "pid": 10, "epoch": 1, "seq": 0, "kernel": "matmul_f16",
                    "grid": [8, 8, 1], "threads_per_threadgroup": [8, 8, 1], "timestamp_ns": 1000}),
        json.dumps({"fmt": 2, "pid": 10, "epoch": 1, "seq": 1, "kernel": "rms_norm",
                    "grid": [4, 1, 1], "threads_per_threadgroup": [32, 1, 1], "timestamp_ns": 2500}),
        json.dumps({"fmt": 2, "pid": 20, "epoch": 2, "seq": 0, "kernel": "matmul_f16",
                    "grid": [16, 16, 1], "threads_per_threadgroup": [8, 8, 1], "timestamp_ns": 4000}),
        json.dumps({"fmt": 2, "pid": 10, "epoch": 1, "seq": 2, "kernel": "matmul_f32",
                    "grid": [2, 2, 1], "threads_per_threadgroup": [8, 8, 1], "timestamp_ns": 5500}),
    ])
    ev_jsonl = "\n".join([
        json.dumps({"ev": "cb", "pid": 10, "epoch": 1, "n": 0}),
        json.dumps({"ev": "dispatch", "pid": 10, "epoch": 1, "n": 1}),
        json.dumps({"ev": "dispatch", "pid": 10, "epoch": 1, "n": 2}),
        json.dumps({"ev": "commit", "pid": 10, "epoch": 1, "n": 3}),
    ])

    code = f"""
import AIRLean.Rec.Info
open AIRLean.Rec.Info

def sampleDisp : String := {_lean_str_literal(disp_jsonl)}
def sampleEv : String := {_lean_str_literal(ev_jsonl)}

#eval (computeInfoFromJsonl sampleDisp none (some sampleEv)).toJson.compress

def flt1 : DispatchFilter := {{ kernelPattern := some "^matmul_.*", pid := some 10 }}
#eval (filterDispatches flt1 (parseDispatchesJsonl sampleDisp)).length

def segs1 : List SegmentInfo := [
  {{ name := "seg_000.jsonl", hasExitOrCrashMeta := true, hasMetaFile := true, mtimeMs := 100, isLatest := false }},
  {{ name := "seg_000.jsonl.meta.jsonl", hasExitOrCrashMeta := true, hasMetaFile := false, mtimeMs := 100, isLatest := false }},
  {{ name := "seg_001.jsonl", hasExitOrCrashMeta := true, hasMetaFile := true, mtimeMs := 200, isLatest := false }},
  {{ name := "seg_002.jsonl", hasExitOrCrashMeta := false, hasMetaFile := true, mtimeMs := 300, isLatest := false }},
  {{ name := "seg_003.jsonl", hasExitOrCrashMeta := false, hasMetaFile := true, mtimeMs := 400, isLatest := true }}
]
def step1 := planStreamPoll {{ maxPending := 2 }} segs1 1000 250 false
def step2 := planStreamPoll step1.nextTracker segs1 2000 250 true
#eval step1.toJson.compress
#eval step2.toJson.compress
"""
    stdout = _run_lean_stdin(code)
    lines = stdout.strip().splitlines()
    info = json.loads(json.loads(lines[0]))
    flt_len = int(lines[1])
    step1 = json.loads(json.loads(lines[2]))
    step2 = json.loads(json.loads(lines[3]))

    assert info["pids"] == [10, 20]
    assert info["launch_count"] == 4
    assert info["unique_kernels"] == 3
    assert info["kernels"][0] == {"kernel": "matmul_f16", "count": 2}
    assert sum(k["count"] for k in info["kernels"]) == info["launch_count"]
    assert info["event_count"] == 4
    assert info["time_span_ns"] == 4500
    assert info["total_bytes"] > 0
    assert flt_len == 2

    # Backpressure cap=2 on 3 closed segments (seg_000, seg_001, seg_002): drops oldest seg_000, processes 001 & 002
    assert step1["to_process"] == ["seg_001.jsonl", "seg_002.jsonl"]
    assert [d["segment"] for d in step1["to_drop"]] == ["seg_000.jsonl"]
    assert step1["still_open"] == ["seg_003.jsonl"]
    # Second poll with force_all=True processes ONLY seg_003 (never double-processes 000/001/002!)
    assert step2["to_process"] == ["seg_003.jsonl"]
    assert set(step2["skipped_already_processed"]) == {"seg_000.jsonl", "seg_001.jsonl", "seg_002.jsonl"}
    assert set(step1["to_process"]).isdisjoint(set(step2["to_process"]))


@pytest.mark.lean
def test_redact_behavioral_suite_no_path_or_secret_leaks():
    """Behavioral `#eval` checks for path/username/hostname/env/payload redaction and idempotence."""
    alice_home = "/" + "Users/" + "alice"
    bob_home = "/" + "home/" + "bob"
    sensitive_record = {
        "phase": "start",
        "executable": f"{alice_home}/dev/secret-app/run.py",
        "cwd": f"{alice_home}/dev/secret-app",
        "argv": ["python3", f"{alice_home}/dev/secret-app/run.py", "--key", "sk-123"],
        "hostname": "Alices-MacBook-Pro.local",
        "username": "alice",
        "origin": f"rec:pid=42 {bob_home}/private/model.py:88 host=buildbox.local",
        "library_path": f"{alice_home}/builds/custom.metallib",
        "caller_image": "/System/Library/Frameworks/Metal.framework/Metal",
        "payload_preview": "RAW_PRIVATE_TENSOR_BYTES",
        "buffers": [
            {"index": 0, "length": 131072, "data": "AAAA", "data_valid": True},
            {"index": 1, "length": 64, "data": "BBBB", "data_valid": True},
        ],
        "env": {
            "OPENAI_API_KEY": "sk-secret-key",
            "GITHUB_TOKEN": "ghp_secret_token",
            "AWS_SECRET_ACCESS_KEY": "super-secret",
            "DB_PASSWORD": "hunter2",
            "AUTH_HEADER": "Bearer xyz",
            "SESSION_COOKIE": "sid=999",
            "HOME": alice_home,
            "USER": "alice",
            "HOSTNAME": "Alices-MacBook-Pro.local",
            "gpu_family": "apple9",
            "macos": "15.3",
            "metal": "32023.1",
        },
    }

    code = f"""
import AIRLean.Rec.Redact
open AIRLean.Rec.Redact

def cfg : RedactConfig := {{ redactPayloads := true, payloadMinBytes := 65536 }}
def rawStr : String := {_lean_str_literal(json.dumps(sensitive_record))}
def red1 : String :=
  match AIRLean.Verdict.JsonLax.parse rawStr with
  | .ok j => (redactJson cfg j).compress
  | .error e => e
def red2 : String :=
  match AIRLean.Verdict.JsonLax.parse red1 with
  | .ok j => (redactJson cfg j).compress
  | .error e => e

#eval red1
#eval (red1 == red2)
#eval redactPath {_lean_str_literal(alice_home)}
#eval redactPath {_lean_str_literal(f"{alice_home}/work/kernel.metal")}
#eval redactPath "libs/deadbeef-kernel.metallib"
#eval redactPath "/System/Library/Frameworks/Metal.framework/Metal"
"""
    stdout = _run_lean_stdin(code)
    lines = stdout.strip().splitlines()
    red_obj = json.loads(json.loads(lines[0]))
    is_idem = lines[1].strip()
    p_home = json.loads(lines[2])
    p_file = json.loads(lines[3])
    p_lib = json.loads(lines[4])
    p_sys = json.loads(lines[5])

    assert is_idem == "true"
    assert p_home == "<redacted>"
    assert "alice" not in p_home
    assert p_file == "<redacted>/kernel.metal"
    assert p_lib == "libs/deadbeef-kernel.metallib"
    assert p_sys == "/System/Library/Frameworks/Metal.framework/Metal"

    red_dump = json.dumps(red_obj)
    for forbidden_leak in (
        alice_home,
        bob_home,
        "alice",
        "Alices-MacBook-Pro.local",
        "buildbox.local",
        "OPENAI_API_KEY",
        "sk-secret-key",
        "GITHUB_TOKEN",
        "ghp_secret_token",
        "AWS_SECRET_ACCESS_KEY",
        "DB_PASSWORD",
        "hunter2",
        "AUTH_HEADER",
        "SESSION_COOKIE",
        "RAW_PRIVATE_TENSOR_BYTES",
    ):
        assert forbidden_leak not in red_dump, f"leaked sensitive string: {forbidden_leak}"

    # Preserves Apple system image & non-sensitive GPU/OS env metadata
    assert red_obj["caller_image"] == "/System/Library/Frameworks/Metal.framework/Metal"
    assert red_obj["env"]["gpu_family"] == "apple9"
    assert red_obj["env"]["macos"] == "15.3"
    assert red_obj["env"]["HOME"] == "<redacted>"
    assert red_obj["env"]["USER"] == "<user>"
    assert red_obj["env"]["HOSTNAME"] == "<host>"
    assert red_obj["payload_preview"] == "<redacted>"
    # Large buffer (>65536) stripped, small buffer (64) preserved
    assert "data" not in red_obj["buffers"][0] and red_obj["buffers"][0]["data_valid"] is False
    assert red_obj["buffers"][1]["data"] == "BBBB"


@pytest.mark.lean
def test_reccmd_all_eight_rpc_ops_end_to_end(tmp_path: Path):
    """Exercise all 8 `Cmd.RecCmd.handleRequest` ops including file reads via `IO.FS.readFile`."""
    rec_path = tmp_path / "sample.jsonl"
    meta_path = tmp_path / "sample.jsonl.meta.jsonl"
    ev_path = tmp_path / "sample.jsonl.events.jsonl"

    dev_home = "/" + "Users/" + "dev"
    rec_path.write_text(
        "\n".join([
            json.dumps({
                "fmt": 2, "pid": 55, "epoch": 1, "seq": 0, "kernel": "attn_fwd",
                "grid": [4, 4, 1], "threads_per_threadgroup": [8, 8, 1],
                "library_path": f"{dev_home}/app/attn.metallib",
                "origin": f"rec:pid=55 {dev_home}/app/train.py:12",
                "timestamp_ns": 10000,
            }),
            json.dumps({
                "fmt": 2, "pid": 55, "epoch": 1, "seq": 1, "kernel": "attn_fwd",
                "grid": [4, 4, 1], "threads_per_threadgroup": [8, 8, 1],
                "library_path": f"{dev_home}/app/attn.metallib",
                "origin": f"rec:pid=55 {dev_home}/app/train.py:18",
                "timestamp_ns": 25000,
            }),
        ]) + "\n",
        encoding="utf-8",
    )
    meta_path.write_text(
        json.dumps({"phase": "start", "pid": 55, "epoch": 1,
                    "format": "airlean-recording", "format_version": "2.5",
                    "requires": ["snapshot-validity", "blob-store"]}) + "\n",
        encoding="utf-8",
    )
    ev_path.write_text(
        json.dumps({"ev": "dispatch", "pid": 55, "epoch": 1, "n": 0}) + "\n",
        encoding="utf-8",
    )

    reqs = [
        {"op": "ping"},
        {"op": "rec_validate", "jsonl": rec_path.read_text(encoding="utf-8")},
        {"op": "rec_validate_file", "path": str(rec_path), "include_sidecars": True},
        {"op": "rec_info", "jsonl": rec_path.read_text(encoding="utf-8")},
        {"op": "rec_info_file", "path": str(rec_path), "filter": {"kernel_pattern": "^attn_"}},
        {"op": "rec_kernels", "path": str(rec_path)},
        {"op": "rec_redact", "path": str(rec_path)},
        {
            "op": "stream_plan",
            "now_ms": 5000,
            "settle_ms": 250,
            "segments": [
                {"name": "rot_0.jsonl", "has_exit_or_crash_meta": True, "has_meta_file": True,
                 "mtime_ms": 100, "is_latest": False},
                {"name": "rot_1.jsonl", "has_exit_or_crash_meta": False, "has_meta_file": True,
                 "mtime_ms": 4900, "is_latest": True},
            ],
        },
        {"op": "does_not_exist"},
    ]

    eval_lines = []
    for req in reqs:
        lit = _lean_str_literal(json.dumps(req))
        eval_lines.append(
            f"#eval do\n"
            f"  let j := (AIRLean.Verdict.JsonLax.parse {lit}).toOption.get!\n"
            f"  let r ← AIRLean.Cmd.RecCmd.handleRequest j\n"
            f"  IO.println r.compress"
        )

    code = "import Cmd.RecCmd\n" + "\n".join(eval_lines)
    stdout = _run_lean_stdin(code)
    responses = [json.loads(line) for line in stdout.strip().splitlines()]
    assert len(responses) == len(reqs)

    r_ping, r_val, r_val_f, r_info, r_info_f, r_kern, r_red, r_stream, r_bad = responses

    assert r_ping["ok"] is True
    assert set(r_ping["ops"]) == {
        "ping", "rec_validate", "rec_validate_file",
        "rec_info", "rec_info_file", "rec_kernels",
        "rec_redact", "stream_plan",
    }

    assert r_val["ok"] is True and r_val["clean"] is True and r_val["exit_code"] == 0
    assert r_val_f["ok"] is True and r_val_f["clean"] is True and r_val_f["record_count"] == 4

    assert r_info["ok"] is True and r_info["info"]["launch_count"] == 2
    assert r_info_f["ok"] is True and r_info_f["info"]["event_count"] == 1
    assert r_info_f["info"]["time_span_ns"] == 15000
    assert r_info_f["filtered_count"] == 2

    assert r_kern["ok"] is True
    assert r_kern["launch_count"] == 2
    assert r_kern["kernels"] == [{"kernel": "attn_fwd", "count": 2}]

    assert r_red["ok"] is True
    assert dev_home not in r_red["redacted_jsonl"]
    assert "<redacted>/attn.metallib" in r_red["redacted_jsonl"]

    assert r_stream["ok"] is True
    assert r_stream["to_process"] == ["rot_0.jsonl"]
    assert r_stream["still_open"] == ["rot_1.jsonl"]

    assert r_bad["ok"] is False and "unknown op" in r_bad["error"]
