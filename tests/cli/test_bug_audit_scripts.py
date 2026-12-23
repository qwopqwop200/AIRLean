"""Regression tests for script and CI workflow bugs (BUG137-BUG146)."""
from __future__ import annotations

import gzip
import importlib.util
import json
import struct
import subprocess
import sys
import zipfile
from pathlib import Path

import pytest

from airlean.errors import ToolError
from airlean.paths import REPO


def _load_script(name: str):
    path = REPO / "scripts" / f"{name}.py"
    spec = importlib.util.spec_from_file_location(f"_bug_audit_{name}", path)
    mod = importlib.util.module_from_spec(spec)
    sys.modules[spec.name] = mod
    spec.loader.exec_module(mod)
    return mod


# ---------------------------------------------------------------------------
# BUG137-BUG140: scripts/lean_forbidden.py
# ---------------------------------------------------------------------------


def _scan_lean(lf, tmp_path: Path, text: str) -> list[str]:
    root = tmp_path / "lean"
    root.mkdir(parents=True, exist_ok=True)
    (root / "Test.lean").write_text(text, encoding="utf-8")
    return lf.scan(root)


def test_bug137_interpolated_string_prefix_across_comments_and_long_spaces(tmp_path: Path):
    """BUG137: `s! /- c -/ "{sorry}"` and `s!` + >64 spaces + `"{sorry}"` must not bypass scan()."""
    lf = _load_script("lean_forbidden")

    cases = [
        'def a := s! /- comment -/ "{by sorry}"\n',
        f'def b := s!{" " * 80}"{{by sorry}}"\n',
        'def c := s!\n-- line comment\n"{by sorry}"\n',
        f'def d := trace{" " * 70}[Meta.debug]{" " * 70}"{{by sorry}}"\n',
    ]
    for idx, src in enumerate(cases):
        bad = _scan_lean(lf, tmp_path / f"c{idx}", src)
        assert any("`sorry`" in hit for hit in bad), (src, bad)

    # Plain string with `{` must still not trigger interpolation or swallow subsequent code.
    plain = 'def p := "{"\ntheorem t : False := by sorry\n'
    bad_plain = _scan_lean(lf, tmp_path / "plain", plain)
    assert any("`sorry`" in hit for hit in bad_plain), bad_plain

    # Non-interpolated identifier ending in `s!` must stay a plain string literal.
    non_interp = 'def q := foo_s! "{sorry}"\n'
    assert _scan_lean(lf, tmp_path / "non_interp", non_interp) == []


def test_bug138_interpolated_braces_comments_chars_raw_strings_and_guillemets(tmp_path: Path):
    """BUG138: comments, char literals, raw strings, and guillemets inside `{...}` cannot close interpolation."""
    lf = _load_script("lean_forbidden")

    cases = [
        'def a := s!"{-- }\nby sorry}"\n',
        'def b := s!"{/- } -/ by sorry}"\n',
        'def c := s!"{/- /- } -/ } -/ by sorry}"\n',
        "def d := s!\"{let _ := '}'; by sorry}\"\n",
        'def e := s!"{let _ := r"\\"; by sorry}"\n',
        'def f := s!"{let _ := r#"}""#; by sorry}"\n',
        'def g := s!"{let «}» := 1; by sorry}"\n',
        'def h := s!"{let x := { a := 1 }; by sorry}"\n',
        'def i := s!"{s!"{by sorry}"}"\n',
        'def j := s!"{let _ := "}"; by sorry}"\n',
    ]
    for idx, src in enumerate(cases):
        bad = _scan_lean(lf, tmp_path / f"i{idx}", src)
        assert any("`sorry`" in hit for hit in bad), (src, bad)

    # Forbidden words only in the literal text outside `{...}` stay ignored.
    benign = 'def ok := s!"sorry {1 + 2} admit"\n'
    assert _scan_lean(lf, tmp_path / "benign", benign) == []


def test_bug139_guillemet_identifiers_do_not_enter_comment_or_string_mode(tmp_path: Path):
    """BUG139: `«/-»`, `«--»`, `«"»` are copied verbatim and cannot blank following code."""
    lf = _load_script("lean_forbidden")

    for idx, ident in enumerate(("«/-»", "«--»", '«"»')):
        src = f"def {ident} := 1\ntheorem t : False := by sorry\n"
        bad = _scan_lean(lf, tmp_path / f"g{idx}", src)
        assert any("`sorry`" in hit for hit in bad), (ident, bad)

    # `«debug».byAsSorry` must still be flagged (copied verbatim, not blanked).
    bad_dbg = _scan_lean(lf, tmp_path / "gdbg", "set_option «debug».byAsSorry true\n")
    assert any("`debug`" in hit for hit in bad_dbg), bad_dbg
    assert any("`byAsSorry`" in hit for hit in bad_dbg), bad_dbg


def test_bug140_lakefile_toml_nested_and_dotted_debug_options(tmp_path: Path):
    """BUG140: unquoted dotted `debug.*` and `[leanOptions.debug]` tables in lakefile.toml are flagged."""
    lf = _load_script("lean_forbidden")

    tomls = [
        'name = "demo"\nleanOptions = { debug.proofAsSorry = true }\n',
        'name = "demo"\n[leanOptions.debug]\nproofAsSorry = true\n',
        'name = "demo"\n[[lean_lib]]\nname = "A"\nleanOptions = { debug.skipKernelTC = true }\n',
    ]
    for idx, content in enumerate(tomls):
        root = tmp_path / f"lake{idx}"
        root.mkdir()
        (root / "lakefile.toml").write_text(content, encoding="utf-8")
        bad = lf.scan(root)
        assert any("lakefile.toml" in hit and "`debug`" in hit for hit in bad), (content, bad)

    # Plain string value `"debug"` (not a `debug.*` option) stays clean.
    clean_root = tmp_path / "lake_clean"
    clean_root.mkdir()
    (clean_root / "lakefile.toml").write_text('name = "demo"\nbuildType = "debug"\n', encoding="utf-8")
    assert lf.scan(clean_root) == []


# ---------------------------------------------------------------------------
# BUG141 & BUG142: scripts/prove_mutants.py and scripts/lean_mutants.py
# ---------------------------------------------------------------------------


def test_bug141_prove_mutants_proof_only_clean_build_counts_as_survived(monkeypatch, capsys):
    """BUG141: `--proof-only` must mark a cleanly-building mutant as `survived` and exit 1."""
    pm = _load_script("prove_mutants")
    m = pm.MUTANTS[0]
    monkeypatch.setattr(pm, "_lake_build", lambda: (True, ""))

    res = pm.run_mutant(m, proof_only=True)
    assert res["status"] == "survived"

    rc = pm.main(["--proof-only", "--only", m.name, "--json"])
    assert rc == 1
    report = json.loads(capsys.readouterr().out)
    assert report["survived"] == 1
    assert report["killed"] == 0
    assert report["results"][0]["status"] == "survived"


@pytest.mark.parametrize("exit_code", [2, 3, 4, 5])
def test_bug142_prove_mutants_nonzero_pytest_error_codes_and_timeout(monkeypatch, capsys, exit_code: int):
    """BUG142: pytest exit codes 2/3/4/5 and timeouts must map to `error` (not `killed-test`) and exit 1."""
    pm = _load_script("prove_mutants")
    m = pm.MUTANTS[0]
    monkeypatch.setattr(pm, "_lake_build", lambda: (True, ""))
    monkeypatch.setattr(pm, "_run_tests", lambda tests: (exit_code, f"pytest error {exit_code}"))

    rc = pm.main(["--only", m.name, "--json"])
    assert rc == 1
    report = json.loads(capsys.readouterr().out)
    assert report["error"] == 1
    assert report["killed"] == 0
    assert report["survived"] == 0
    assert report["results"][0]["status"] == "error"


def test_bug142_prove_mutants_timeout_and_real_test_kill(monkeypatch):
    """BUG142: timeout -> `error`, exit 1 -> `killed-test`, exit 0 -> `survived` in prove_mutants."""
    pm = _load_script("prove_mutants")
    m = pm.MUTANTS[0]
    monkeypatch.setattr(pm, "_lake_build", lambda: (True, ""))

    def _raise_timeout(*args, **kwargs):
        raise subprocess.TimeoutExpired(cmd="pytest", timeout=300)

    monkeypatch.setattr(pm.subprocess, "run", _raise_timeout)
    assert pm.run_mutant(m)["status"] == "error"

    monkeypatch.setattr(pm, "_run_tests", lambda tests: (1, "FAILED test_x"))
    assert pm.run_mutant(m)["status"] == "killed-test"

    monkeypatch.setattr(pm, "_run_tests", lambda tests: (0, "1 passed"))
    assert pm.run_mutant(m)["status"] == "survived"


@pytest.mark.parametrize("exit_code", [2, 3, 4, 5])
def test_bug142_lean_mutants_error_codes_and_timeout(monkeypatch, capsys, exit_code: int):
    """BUG142: lean_mutants maps only pytest exit 1 to `killed-test`, 0 to `survived`, others/timeout to `error`."""
    lm = _load_script("lean_mutants")
    m = lm.MUTANTS[0]

    def _fake_run(cmd, **kwargs):
        if "lake" in str(cmd[0]):
            return subprocess.CompletedProcess(cmd, 0, "", "")
        return subprocess.CompletedProcess(cmd, exit_code, "", f"pytest error {exit_code}")

    monkeypatch.setattr(lm.subprocess, "run", _fake_run)
    res = lm.run_mutant(m)
    assert res.status == "error"

    rep = lm.summarize([res])
    assert rep["total"] == 1
    assert rep["killed"] == 0
    assert rep["survived"] == 0
    assert rep["error"] == 1
    assert rep["kill_rate"] == 0.0

    monkeypatch.setattr(lm, "run_mutants", lambda selected, **kw: [res])
    assert lm.main(["--only", m.name, "--json"]) == 1
    out = json.loads(capsys.readouterr().out)
    assert out["error"] == 1
    assert out["killed"] == 0


def test_bug142_lean_mutants_timeout_and_exit_one(monkeypatch):
    """BUG142: TimeoutExpired in lean_mutants is `error`, while pytest exit 1 is `killed-test`."""
    lm = _load_script("lean_mutants")
    m = lm.MUTANTS[0]

    def _timeout_run(cmd, **kwargs):
        if "lake" in str(cmd[0]):
            return subprocess.CompletedProcess(cmd, 0, "", "")
        raise subprocess.TimeoutExpired(cmd=cmd, timeout=120)

    monkeypatch.setattr(lm.subprocess, "run", _timeout_run)
    assert lm.run_mutant(m).status == "error"

    def _fail_run(cmd, **kwargs):
        if "lake" in str(cmd[0]):
            return subprocess.CompletedProcess(cmd, 0, "", "")
        return subprocess.CompletedProcess(cmd, 1, "FAILED tests/foo.py::test_bar\n", "")

    monkeypatch.setattr(lm.subprocess, "run", _fail_run)
    assert lm.run_mutant(m).status == "killed-test"


# ---------------------------------------------------------------------------
# BUG143: .github/workflows/lean.yml
# ---------------------------------------------------------------------------


def test_bug143_lean_workflow_macos_cache_keys_match_ci():
    """BUG143: `mutants-weekly` and `lean-cache.yml` match `ci.yml`'s macOS runner and cache keys."""
    import yaml

    lean_wf = yaml.safe_load((REPO / ".github" / "workflows" / "lean.yml").read_text(encoding="utf-8"))
    ci_wf = yaml.safe_load((REPO / ".github" / "workflows" / "ci.yml").read_text(encoding="utf-8"))
    warm_wf = yaml.safe_load((REPO / ".github" / "workflows" / "lean-cache.yml").read_text(encoding="utf-8"))

    weekly = lean_wf["jobs"]["mutants-weekly"]
    ci_macos = ci_wf["jobs"]["checks"]
    ci_tests = ci_wf["jobs"]["tests"]
    warm_job = warm_wf["jobs"]["warm-macos-lean-cache"]

    assert ci_macos["runs-on"] in {"macos-26", "${{ needs.route.outputs.runner }}"}
    if ci_macos["runs-on"] == "${{ needs.route.outputs.runner }}":
        route_run = "\n".join(str(s.get("run", "")) for s in ci_wf["jobs"]["route"]["steps"])
        assert '"macos-26"' in route_run
    assert weekly["runs-on"] == "macos-26"
    assert warm_job["runs-on"] == "macos-26"
    needs = ci_tests.get("needs", [])
    assert needs == "checks" or "checks" in needs

    lean_cache = next(s for s in weekly["steps"] if str(s.get("uses", "")).startswith("actions/cache/restore@"))
    ci_cache = next(
        s for s in ci_macos["steps"] if str(s.get("uses", "")).startswith("actions/cache@")
    )
    warm_cache = next(s for s in warm_job["steps"] if str(s.get("uses", "")).startswith("actions/cache@"))

    assert "lean-bins-macos26-" in ci_cache["with"]["key"]
    assert "lean-bins-macos15-" not in ci_cache["with"]["key"]
    assert "lean-bins-macos15-" not in ci_cache["with"]["restore-keys"]
    assert lean_cache["with"]["key"] == ci_cache["with"]["key"]
    assert lean_cache["with"]["restore-keys"] == ci_cache["with"]["restore-keys"]
    assert warm_cache["with"]["key"] == ci_cache["with"]["key"]
    assert warm_cache["with"]["restore-keys"] == ci_cache["with"]["restore-keys"]


# ---------------------------------------------------------------------------
# BUG144: scripts/prepublish_audit.py
# ---------------------------------------------------------------------------


def test_bug144_wheel_chunked_bundled_binary_and_budget_reporting(tmp_path: Path, monkeypatch):
    """BUG144: bundled binaries are scanned in overlapping chunks without silent truncation, and
    wheel budget errors report the actual wheel budget rather than MAX_BYTES."""
    pa = _load_script("prepublish_audit")

    # Small chunk/overlap so we can test boundary-straddling and deep-offset leaks quickly.
    monkeypatch.setattr(pa, "STREAM_CHUNK_BYTES", 512)
    monkeypatch.setattr(pa, "STREAM_OVERLAP_BYTES", 64)
    monkeypatch.setattr(pa, "WHL_MAX_BYTES", 4096)

    leak1 = ("/Us" + "ers/alice/boundary").encode("ascii")
    leak2 = ("/ho" + "me/bob/deep_offset").encode("ascii")
    # Build a 2500-byte binary where leak1 straddles the 512-byte chunk boundary and leak2 is past 2000.
    buf = bytearray(b"\x00" * 2500)
    buf[506 : 506 + len(leak1)] = leak1
    buf[2200 : 2200 + len(leak2)] = leak2

    whl = tmp_path / "pkg-1.0.0-py3-none-macosx_15_0_arm64.whl"
    with zipfile.ZipFile(whl, "w", compression=zipfile.ZIP_DEFLATED) as zf:
        zf.writestr("airlean/_lean/lib/libleanshared.dylib", bytes(buf))

    fails = pa.audit([("pkg.whl", whl)])
    local_hits = [what for kind, what in fails if kind == "local-path"]
    assert len(local_hits) == 2, fails
    assert any("/Us" + "ers/alice/" in h for h in local_hits), local_hits
    assert any("/ho" + "me/bob/" in h for h in local_hits), local_hits

    # Bundled binary exceeding WHL_MAX_BYTES must report the actual wheel budget (4096), not MAX_BYTES.
    over_whl = tmp_path / "over-1.0.0-py3-none-macosx_15_0_arm64.whl"
    with zipfile.ZipFile(over_whl, "w", compression=zipfile.ZIP_DEFLATED) as zf:
        zf.writestr("airlean/_lean/lib/libleanshared.dylib", b"\x00" * 5000)

    over_fails = pa.audit([("over.whl", over_whl)])
    assert any(
        kind == "archive" and "4096-byte archive budget" in what for kind, what in over_fails
    ), over_fails


def test_bug144_audit_git_ref_bounds_gzip_reads(tmp_path: Path, monkeypatch):
    """BUG144: `audit_git_ref` must stream `.gz` via bounded `GzipFile.read(MAX_BYTES + 1)`, not `gzip.decompress`."""
    pa = _load_script("prepublish_audit")

    repo = tmp_path / "repo"
    repo.mkdir()
    subprocess.run(["git", "init", "-q"], cwd=repo, check=True)
    subprocess.run(["git", "config", "user.email", "ci@example.com"], cwd=repo, check=True)
    subprocess.run(["git", "config", "user.name", "CI"], cwd=repo, check=True)
    (repo / "big.txt.gz").write_bytes(gzip.compress(b"A" * 4096))
    subprocess.run(["git", "add", "big.txt.gz"], cwd=repo, check=True)
    subprocess.run(["git", "commit", "-q", "-m", "init"], cwd=repo, check=True)

    monkeypatch.chdir(repo)
    monkeypatch.setattr(pa, "MAX_BYTES", 512)

    def _forbid_decompress(*args, **kwargs):
        raise AssertionError("audit_git_ref must not call unbounded gzip.decompress")

    monkeypatch.setattr(pa.gzip, "decompress", _forbid_decompress)

    nfiles, fails, _leads = pa.audit_git_ref("HEAD")
    assert nfiles == 1
    assert any(kind == "archive" and "truncated at 512 bytes" in what for kind, what in fails), fails


# ---------------------------------------------------------------------------
# BUG145: scripts/build_wheel.py
# ---------------------------------------------------------------------------


def _make_fat_binary(magic: int, slices: list[tuple[int, bytes]]) -> bytes:
    """Construct a Mach-O universal binary with `FAT_MAGIC` or `FAT_MAGIC_64`."""
    entry_fmt = ">IIQQII" if magic == 0xCAFEBABF else ">IIIII"
    entry_size = struct.calcsize(entry_fmt)
    offset = 8 + len(slices) * entry_size
    parts = [struct.pack(">II", magic, len(slices))]
    body = bytearray()
    for cputype, payload in slices:
        if magic == 0xCAFEBABF:
            parts.append(struct.pack(entry_fmt, cputype, 0, offset, len(payload), 14, 0))
        else:
            parts.append(struct.pack(entry_fmt, cputype, 0, offset, len(payload), 14))
        body.extend(payload)
        offset += len(payload)
    return b"".join(parts) + bytes(body)


def test_bug145_verify_arm64_macho_validates_fat_slices_and_rejects_java_class(tmp_path: Path):
    """BUG145: `_verify_arm64_macho` inspects `nfat_arch` and slice `cputype` on fat headers."""
    bw = _load_script("build_wheel")
    arm64_slice = struct.pack("<II", 0xFEEDFACF, 0x0100000C) + b"\x00" * 16
    x86_slice = struct.pack("<II", 0xFEEDFACF, 0x01000007) + b"\x00" * 16

    # Valid thin arm64
    p_thin = tmp_path / "thin_arm64"
    p_thin.write_bytes(arm64_slice)
    bw._verify_arm64_macho(p_thin)

    # Valid universal FAT_MAGIC (x86_64 + arm64) and FAT_MAGIC_64 (arm64)
    p_fat32 = tmp_path / "fat32_universal"
    p_fat32.write_bytes(_make_fat_binary(0xCAFEBABE, [(0x01000007, x86_slice), (0x0100000C, arm64_slice)]))
    bw._verify_arm64_macho(p_fat32)

    p_fat64 = tmp_path / "fat64_universal"
    p_fat64.write_bytes(_make_fat_binary(0xCAFEBABF, [(0x0100000C, arm64_slice)]))
    bw._verify_arm64_macho(p_fat64)

    # Invalid: x86_64-only FAT_MAGIC and FAT_MAGIC_64
    for name, magic in (("fat32_x86_only", 0xCAFEBABE), ("fat64_x86_only", 0xCAFEBABF)):
        p_x86 = tmp_path / name
        p_x86.write_bytes(_make_fat_binary(magic, [(0x01000007, x86_slice)]))
        with pytest.raises(ToolError, match="without an arm64 slice"):
            bw._verify_arm64_macho(p_x86)

    # Invalid: Java .class file (`0xCAFEBABE`, minor=0, major=61 -> nfat_arch=61)
    p_java = tmp_path / "Hello.class"
    p_java.write_bytes(struct.pack(">IHH", 0xCAFEBABE, 0, 61) + b"\x00" * 128)
    with pytest.raises(ToolError, match="invalid Mach-O fat header"):
        bw._verify_arm64_macho(p_java)

    # Invalid: fat header with 0 archs or mismatched inner slice header
    p_zero = tmp_path / "fat_zero"
    p_zero.write_bytes(struct.pack(">II", 0xCAFEBABE, 0))
    with pytest.raises(ToolError, match="invalid Mach-O fat header"):
        bw._verify_arm64_macho(p_zero)

    p_spoof = tmp_path / "fat_spoof"
    p_spoof.write_bytes(_make_fat_binary(0xCAFEBABE, [(0x0100000C, x86_slice)]))
    with pytest.raises(ToolError, match="arm64 fat slice is not arm64 Mach-O"):
        bw._verify_arm64_macho(p_spoof)


# ---------------------------------------------------------------------------
# BUG146: scripts/ledger.py
# ---------------------------------------------------------------------------


def test_bug146_ledger_diff_checks_union_of_keys_and_finding_multiplicity():
    """BUG146: `ledger.diff` detects keys added only in `new` and finding multiplicity changes."""
    ledger = _load_script("ledger")

    f1 = {"kind": "oob-read", "tier": "DEFINITE", "kernel": "k1", "line": 10}

    # New keys only in `new` (e.g. lean_cannot_check, lean_no_checker, disagreements) must be reported.
    old = {"run1": {"launches": 5, "counts": {}, "findings": [f1]}}
    new = {
        "run1": {
            "launches": 5,
            "lean_cannot_check": {"k2": 1},
            "lean_no_checker": {"k3": 2},
            "disagreements": [{"kernel": "k1"}],
            "counts": {},
            "findings": [f1, f1],
        }
    }
    changes = ledger.diff(old, new)
    assert any("disagreements" in c for c in changes), changes
    assert any("lean_cannot_check" in c for c in changes), changes
    assert any("lean_no_checker" in c for c in changes), changes
    plus_lines = [c for c in changes if c.startswith("run1: + ")]
    assert len(plus_lines) == 1, changes

    # Multiplicity decrease ([f1, f1] -> [f1]) must emit one `-` line.
    old_dup = {"run1": {"launches": 5, "counts": {}, "findings": [f1, f1]}}
    new_one = {"run1": {"launches": 5, "counts": {}, "findings": [f1]}}
    dec = ledger.diff(old_dup, new_one)
    assert len(dec) == 1 and dec[0].startswith("run1: - "), dec

    # Identical multiplicity emits no diff.
    assert ledger.diff(old_dup, old_dup) == []
