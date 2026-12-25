"""Unified E2E, contract, Lean native-suite, CLI, Metal host, SDK, and hygiene tests."""
from __future__ import annotations

import dataclasses
import gzip
import importlib
import inspect
import json
import os
import re
import subprocess
import sys
import tomllib
from pathlib import Path

import pytest

import airlean
from airlean import (
    BufferBinding,
    Dispatch,
    Finding,
    NotRecordedError,
    Options,
    client,
    errors,
    load_jsonl,
    pytest_plugin,
    recorder,
)
from airlean import __main__ as cli_main
from airlean import analyze as analyze_mod
from airlean import lean as leanexe

ROOT = Path(__file__).resolve().parents[1]
LEAN_DIR = ROOT / "lean"
CONTRACT = json.loads((ROOT / "tests" / "api-v1.json").read_text(encoding="utf-8"))
FX = Path(__file__).resolve().parent / "fixtures" / "regress"
MANIFEST = json.loads((FX / "manifest.json").read_text(encoding="utf-8"))
SEM_CASES = [c for c in MANIFEST if "buggy_ll" in c]
LINK_RE = re.compile(r"\[[^\]]+\]\(([^)]+)\)")


def _lean_env() -> dict[str, str]:
    env = dict(os.environ)
    extra = f"{Path.home() / '.elan' / 'bin'}:/opt/homebrew/bin:/usr/local/bin"
    env["PATH"] = f"{extra}:{env.get('PATH', '')}"
    return env


def _run_cli(*args: str) -> subprocess.CompletedProcess[str]:
    bin_path = leanexe.require(leanexe.PROD_BIN, "native CLI E2E")
    return subprocess.run([str(bin_path), "cli", *args], capture_output=True, text=True, timeout=120)


# --- Lean native suites, audits, contracts, fixtures & hygiene ---


def test_airlean_test_native_suite_passes() -> None:
    """All 37 compiled native Lean 4 suites (Waves 1-9, Core 1-6, Verdict, Prove, NativeCli) pass."""
    test_bin = leanexe.path(leanexe.TEST_BIN)
    assert test_bin.is_file(), f"missing {test_bin}"
    proc = subprocess.run([str(test_bin), "native-suite"], capture_output=True, text=True, timeout=60)
    assert proc.returncode == 0, f"native-suite failed:\n{proc.stdout}\n{proc.stderr}"
    assert "native-suite: 37/37 passed" in proc.stdout, proc.stdout


def test_lean_forbidden_clean() -> None:
    """Zero sorry/admit/native_decide/extern/unsafe/implemented_by/csimp/bv_decide/debug.* under lean/."""
    proc = subprocess.run(
        [sys.executable, str(ROOT / "scripts" / "audit.py"), "--forbidden", str(LEAN_DIR)],
        capture_output=True,
        text=True,
        timeout=60,
    )
    assert proc.returncode == 0, f"audit --forbidden failed:\n{proc.stdout}\n{proc.stderr}"
    assert "clean:" in proc.stdout


def test_lean_binaries_are_fresh_and_stamped() -> None:
    assert not leanexe.stale(leanexe.PROD_BIN)
    assert not leanexe.stale(leanexe.TEST_BIN)


@pytest.mark.slow
def test_axiom_and_statements_audit() -> None:
    for script in ("AxiomAudit.lean", "StatementsAudit.lean"):
        proc = subprocess.run(
            ["lake", "env", "lean", script],
            cwd=LEAN_DIR,
            env=_lean_env(),
            capture_output=True,
            text=True,
            timeout=300,
        )
        assert proc.returncode == 0, f"{script} failed:\n{proc.stdout}\n{proc.stderr}"


def _resolve_python_symbol(dotted: str):
    parts = dotted.split(".")
    for split in range(len(parts), 0, -1):
        try:
            obj = importlib.import_module(".".join(parts[:split]))
            for attr in parts[split:]:
                obj = getattr(obj, attr)
            return obj
        except (ModuleNotFoundError, AttributeError):
            continue
    raise AssertionError(f"contract symbol not found: {dotted}")


def test_python_public_api_contract() -> None:
    for dotted, spec in CONTRACT["python"].items():
        obj = _resolve_python_symbol(dotted)
        if "value" in spec:
            assert obj == spec["value"], f"{dotted}: got {obj!r}, want {spec['value']!r}"
        if "members" in spec:
            if isinstance(obj, (set, frozenset)):
                missing = set(spec["members"]) - set(obj)
                assert not missing, f"{dotted}: missing members {sorted(missing)}"
            else:
                dc_fields = {f.name for f in dataclasses.fields(obj)} if dataclasses.is_dataclass(obj) else set()
                for member in spec["members"]:
                    assert hasattr(obj, member) or member in dc_fields, f"{dotted}: missing member {member}"
        if "params" in spec:
            sig = inspect.signature(obj)
            params = list(sig.parameters.values())
            got = [p.name for p in params]
            want = [p[0] for p in spec["params"]]
            assert got[: len(want)] == want, f"{dotted}: params mismatch got={got} want={want}"
            for extra in params[len(want) :]:
                assert extra.default is not inspect.Parameter.empty, f"{dotted}: extra required param {extra.name}"


def test_c_recorder_exports_contract() -> None:
    src = (ROOT / "airlean" / "interpose.m").read_text(encoding="utf-8")
    for decl in CONTRACT["c"]:
        fn_name = re.search(r"\b(mtlrec_\w+)\s*\(", decl)
        assert fn_name is not None, f"bad C decl in contract: {decl}"
        assert fn_name.group(1) in src, f"missing C export {fn_name.group(1)} in interpose.m"


def test_native_lean_cli_flags_contract() -> None:
    """Every CLI command and flag in `tests/api-v1.json` is served natively by `airlean-bin cli`."""
    bin_path = leanexe.require(leanexe.PROD_BIN, "contract test")
    flag_re = re.compile(r"(?<![\w-])(--?[A-Za-z][A-Za-z0-9-]*)")
    for cmd_str, expected_flags in CONTRACT["cli"].items():
        parts = cmd_str.split()[1:]
        proc = subprocess.run([str(bin_path), "cli", *parts, "--help"], capture_output=True, text=True, timeout=30)
        assert proc.returncode == 0, f"{cmd_str} --help failed (rc={proc.returncode}): {proc.stderr}"
        found = set(flag_re.findall(proc.stdout))
        missing = sorted(set(expected_flags) - found)
        assert not missing, f"{cmd_str} --help missing contract flags: {missing}\n{proc.stdout}"


def test_pytest_plugin_options_contract() -> None:
    src = (ROOT / "airlean" / "pytest_plugin.py").read_text(encoding="utf-8")
    for opt in CONTRACT["pytest"]:
        assert f'"{opt}"' in src, f"missing pytest option {opt} in airlean/pytest_plugin.py"


def test_manifest_covers_section_b_upstream_bugs() -> None:
    refs = {c["upstream"] for c in MANIFEST}
    for ref in (
        "ml-explore/mlx#4772",
        "ml-explore/mlx#4740",
        "ml-explore/mlx#4430",
        "ml-explore/mlx#4750",
        "ml-explore/mlx#4653",
        "ml-explore/mlx#4807",
        "ml-explore/mlx#4717",
        "pytorch/pytorch#207900",
    ):
        assert ref in refs


@pytest.mark.parametrize("case", [pytest.param(c, id=c["id"]) for c in SEM_CASES])
def test_regression_fixture_manifest_integrity(case: dict) -> None:
    """Every committed known-bug regression fixture decompresses cleanly and parses as a valid Dispatch."""
    with gzip.open(FX / case["dispatch"], "rt", encoding="utf-8") as fh:
        ds = [Dispatch.from_json(line) for line in fh if line.strip()]
    assert len(ds) >= 1 and ds[0].kernel == case["kernel"]
    buggy_ll = gzip.decompress((FX / case["buggy_ll"]).read_bytes())
    assert b"define " in buggy_ll
    if "fixed_ll" in case:
        fixed_ll = gzip.decompress((FX / case["fixed_ll"]).read_bytes())
        assert b"define " in fixed_ll


def test_markdown_relative_links_resolve() -> None:
    md_files = [
        ROOT / "README.md",
        ROOT / "AGENTS.md",
        *(ROOT / "docs").rglob("*.md"),
        *(ROOT / ".github").rglob("*.md"),
    ]
    broken: list[str] = []
    for md in md_files:
        if not md.is_file():
            continue
        text = re.sub(r"```.*?```", "", md.read_text(encoding="utf-8"), flags=re.S)
        for raw_target in LINK_RE.findall(text):
            target = raw_target.split("#", 1)[0].strip()
            if not target or target.startswith(("http://", "https://", "mailto:", "file://")):
                continue
            resolved = (md.parent / target).resolve()
            if not resolved.exists():
                broken.append(f"{md.relative_to(ROOT)} -> {raw_target}")
    assert not broken, "broken doc links:\n" + "\n".join(broken)


def test_audit_and_hw_sync() -> None:
    for cmd in (
        [sys.executable, str(ROOT / "scripts" / "audit.py"), "--no-wildcard"],
        [sys.executable, str(ROOT / "scripts" / "audit.py")],
        [sys.executable, str(ROOT / "scripts" / "sync_hw_profiles.py"), "--check"],
    ):
        proc = subprocess.run(cmd, cwd=ROOT, capture_output=True, text=True, timeout=120)
        assert proc.returncode == 0, f"{cmd} failed:\n{proc.stdout}\n{proc.stderr}"


def test_pyproject_has_zero_pyobjc_or_numpy_runtime_deps() -> None:
    data = tomllib.loads((ROOT / "pyproject.toml").read_text(encoding="utf-8"))
    deps = data["project"].get("dependencies") or []
    assert deps == [], f"expected zero third-party runtime dependencies, got {deps}"


# --- Native CLI & Objective-C Metal host E2E ---


def test_version_help_env_completion() -> None:
    r = _run_cli("--version")
    assert r.returncode == 0 and r.stdout.strip().startswith("airlean ")
    assert cli_main.main(["--version"]) == 0

    h = _run_cli("--help")
    assert h.returncode == 0 and "usage:" in h.stdout

    env_r = _run_cli("env", "--out", "/tmp/rec.jsonl")
    assert env_r.returncode == 0
    assert "DYLD_INSERT_LIBRARIES" in env_r.stdout and "MTLREC_OUT" in env_r.stdout

    for shell in ("bash", "zsh", "fish"):
        comp = _run_cli("completion", shell)
        assert comp.returncode == 0 and comp.stdout.strip()


@pytest.mark.toolchain
def test_native_demo_buggy_and_fixed() -> None:
    r = _run_cli("demo")
    assert r.returncode == 0, f"demo failed:\n{r.stdout}\n{r.stderr}"
    assert "oob-write DEFINITE proved" in r.stdout
    assert "0 findings" in r.stdout


@pytest.mark.toolchain
def test_native_kernel_buggy_vs_fixed(tmp_path: Path) -> None:
    buggy = tmp_path / "buggy.metal"
    buggy.write_text(
        "#include <metal_stdlib>\nusing namespace metal;\n"
        "kernel void oob_k(device int* out [[buffer(0)]], uint gid [[thread_position_in_grid]]) {\n"
        "  out[gid + 64] = int(gid);\n"
        "}\n",
        encoding="utf-8",
    )
    fixed = tmp_path / "fixed.metal"
    fixed.write_text(
        "#include <metal_stdlib>\nusing namespace metal;\n"
        "kernel void ok_k(device int* out [[buffer(0)]], uint gid [[thread_position_in_grid]]) {\n"
        "  if (gid < 4) out[gid] = int(gid);\n"
        "}\n",
        encoding="utf-8",
    )
    rb = _run_cli("kernel", str(buggy), "--kernel", "oob_k", "--grid", "8", "--threadgroup", "8", "--no-gpu", "--json")
    assert rb.returncode == 1, f"expected rc=1 for buggy kernel:\n{rb.stdout}\n{rb.stderr}"
    jb = json.loads(rb.stdout.strip().splitlines()[-1])
    assert any(f.get("kind") == "oob-write" for f in (jb.get("findings") or [])), jb

    rf = _run_cli("kernel", str(fixed), "--kernel", "ok_k", "--grid", "4", "--threadgroup", "4", "--no-gpu", "--json")
    assert rf.returncode == 0, f"{rf.stdout}\n{rf.stderr}"
    jf = json.loads(rf.stdout.strip().splitlines()[-1])
    assert jf.get("findings") == [], jf


def test_native_analyze_formats_and_diff(tmp_path: Path) -> None:
    rec = tmp_path / "empty.jsonl"
    rec.write_text("", encoding="utf-8")
    (tmp_path / "empty.jsonl.meta.jsonl").write_text('{"phase":"start","pid":1,"epoch":0}\n', encoding="utf-8")
    for fmt in ("json", "sarif", "junit", "markdown", "html"):
        r = _run_cli("analyze", str(rec), "--no-gpu", "--no-hazard", "--format", fmt)
        assert r.returncode in (0, 3), f"format={fmt} rc={r.returncode} stderr={r.stderr}\nstdout={r.stdout}"
        assert r.stdout.strip()

    old_f = tmp_path / "old.json"
    new_f = tmp_path / "new.json"
    doc = {"schema": "airlean-findings", "schema_version": 1, "findings": [], "coverage": {"launches": 1, "full": 1}}
    old_f.write_text(json.dumps(doc), encoding="utf-8")
    new_f.write_text(json.dumps(doc), encoding="utf-8")
    dr = _run_cli("diff", str(old_f), str(new_f), "--json")
    assert dr.returncode == 0, dr.stderr
    assert json.loads(dr.stdout)["exit_code"] == 0


def test_native_wave_and_utility_commands(tmp_path: Path) -> None:
    doc_r = _run_cli("doctor", "--json")
    assert doc_r.returncode in (0, 1), doc_r.stderr
    doc_j = json.loads(doc_r.stdout.strip().splitlines()[-1])
    assert isinstance(doc_j.get("checks"), dict) and "metal_host" in doc_j["checks"], doc_j

    osv_r = _run_cli("osv", "check", "--version", "0.32.4", "--json")
    assert osv_r.returncode in (0, 1), osv_r.stderr
    osv_j = json.loads(osv_r.stdout.strip().splitlines()[-1])
    assert "ok" in osv_j, osv_j

    lit_r = _run_cli("hw-litmus", "--profile", "m4-pro-macos26", "--kinds", "mp", "--json")
    assert lit_r.returncode in (0, 1), lit_r.stderr
    lit_j = json.loads(lit_r.stdout.strip().splitlines()[-1])
    assert isinstance(lit_j, dict), lit_j

    init_dir = tmp_path / "proj"
    init_dir.mkdir()
    ri = _run_cli("init", "--dir", str(init_dir))
    assert ri.returncode == 0, ri.stderr
    assert _run_cli("wavecheck", "ping").returncode == 0


def test_metal_host_builds_and_reports_info() -> None:
    host_bin = ROOT / "out" / "bin" / "airlean-metal-host"
    host_bin.parent.mkdir(parents=True, exist_ok=True)
    build = subprocess.run(
        [
            "clang", "-fobjc-arc", "-O2", "-Wall", "-Wextra", "-Werror",
            "-framework", "Foundation", "-framework", "Metal",
            str(ROOT / "lean" / "ffi" / "metal_host.m"),
            "-o", str(host_bin),
        ],
        cwd=ROOT,
        capture_output=True,
        text=True,
        timeout=120,
    )
    assert build.returncode == 0, f"clang metal_host.m failed:\n{build.stdout}\n{build.stderr}"
    assert host_bin.is_file()

    info = subprocess.run([str(host_bin), "--info"], capture_output=True, text=True, timeout=30)
    assert info.stdout.strip(), info.stderr
    data = json.loads(info.stdout.strip())
    assert "available" in data and "ok" in data
    assert info.returncode == (0 if data["ok"] else 1), f"rc={info.returncode} data={data}"
    if data["available"]:
        assert data["ok"] is True and "name" in data and "gpu_family" in data
    else:
        assert data["ok"] is False and "error" in data

    bin_path = leanexe.require(leanexe.PROD_BIN, "metal-info test")
    cli_info = subprocess.run(
        [str(bin_path), "nativecli", "metal-info", "--host-bin", str(host_bin)],
        capture_output=True,
        text=True,
        timeout=30,
    )
    assert cli_info.stdout.strip(), cli_info.stderr
    cli_data = json.loads(cli_info.stdout.strip())
    assert cli_info.returncode == info.returncode, f"cli rc={cli_info.returncode} host rc={info.returncode}"
    assert cli_data["ok"] == data["ok"]
    assert cli_data["available"] == data["available"]


# --- Python SDK, recorder (`interpose.m`) & pytest plugin ---


def test_dispatch_and_load_jsonl_roundtrip(tmp_path: Path) -> None:
    d = Dispatch(
        kernel="add_k",
        grid=(64, 1, 1),
        threads_per_threadgroup=(32, 1, 1),
        buffers=[BufferBinding(index=0, length=256, data=b"\x00" * 256, data_valid=True)],
        seq=1,
    )
    rec = tmp_path / "r.jsonl"
    rec.write_text(d.to_json() + "\n", encoding="utf-8")
    loaded = load_jsonl(str(rec))
    assert len(loaded) == 1 and loaded[0].kernel == "add_k" and loaded[0].grid == (64, 1, 1)


def test_exit_codes_and_api_guard() -> None:
    assert errors.exit_code([]) == errors.OK
    f_def = Finding(kind="oob-write", tier=airlean.DEFINITE, kernel="k", message="oob")
    assert errors.exit_code([f_def]) == errors.FINDINGS
    st_tool = errors.RunStatus(tool_failures=["boom"])
    assert errors.exit_code([], st_tool) == errors.TOOL
    assert errors.exit_code([f_def], st_tool) == errors.FINDINGS
    st_untr = errors.RunStatus(untrusted=["empty"])
    assert errors.exit_code([], st_untr) == errors.UNTRUSTED
    st_int = errors.RunStatus(interrupted=True)
    assert errors.exit_code([], st_int) == errors.UNTRUSTED
    assert any("interrupted" in n for n in st_int.notes())
    assert not client.running()
    with pytest.raises(NotRecordedError):
        airlean.check(lambda: None)


def test_analysis_from_json_handles_int_coverage_and_suppressed_metadata() -> None:
    doc = {
        "findings": [
            {
                "tier": "definite",
                "kind": "oob-write",
                "kernel": "k1",
                "message": "oob",
                "rule": "sem/oob",
                "fingerprint": "abcdef0123456789",
                "suppressed": "known issue",
                "suppressed_bool": True,
                "seq": 3,
                "group": 1,
            },
            {
                "tier": "confirmed",
                "kind": "race",
                "kernel": "k2",
                "message": "race",
                "suppressed": "",
                "suppressed_bool": True,
            },
        ],
        "coverage": {
            "launches": 5,
            "full": 2,
            "sampled": 2,
            "time_limited": 1,
            "apple_replayed": 3,
            "apple_not_replayed": {"unsupported": 1},
        },
        "not_analysed": [["k3", "unsupported"], {"bad": "shape"}, ["only_one"]],
    }
    res = analyze_mod._analysis_from_json(doc, [], Options())
    assert len(res.coverage.sampled) == 2
    assert len(res.coverage.time_limited) == 1
    assert res.coverage.apple_replayed == 3
    assert res.coverage.apple_not_replayed == {"unsupported": 1}
    assert res.not_analysed == [("k3", "unsupported")]
    assert res.findings[0].details["suppressed"] == "known issue"
    assert res.findings[0].details["fingerprint"] == "abcdef0123456789"
    assert res.findings[1].details["suppressed"] is True
    assert errors.exit_code(res.findings) == errors.OK


def test_lean_exe_test_subcmds_and_host_bin() -> None:
    expected = (
        "accesscheck", "evaltest", "memcheck", "recread", "intcheck", "boundsgen", "airparse",
        "grouptest", "floatcheck", "shadowcheck", "symbenum", "drtest", "native-suite",
    )
    assert leanexe.TEST_SUBCMDS == expected
    for name in expected:
        assert leanexe.host_bin(name) == leanexe.TEST_BIN
    for name in leanexe.PROD_SUBCMDS:
        assert leanexe.host_bin(name) == leanexe.PROD_BIN
    with pytest.raises(ValueError):
        leanexe.host_bin("nonexistent-subcmd")


def test_pytest_plugin_terminal_summary_reads_output_and_xdist_results(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    sarif_p = tmp_path / "out.sarif"
    html_p = tmp_path / "out.html"
    sess = tmp_path / "xdist"
    sess.mkdir()
    (sess / "worker-gw0.results.jsonl").write_text(
        json.dumps({"nodeid": "t.py::test_a", "launches": 2, "findings": [], "err": ""}) + "\n",
        encoding="utf-8",
    )

    class _FakeReporter:
        def __init__(self) -> None:
            self.lines: list[str] = []

        def section(self, _title: str) -> None:
            pass

        def write_line(self, line: str) -> None:
            self.lines.append(line)

    class _FakeConfig:
        stash = pytest.Stash()

    st = pytest_plugin._State(
        folder=tmp_path,
        main=str(tmp_path / "idle.jsonl"),
        owned=False,
        fail_on=frozenset({"definite", "confirmed"}),
        keep=False,
        session_dir=sess,
        sarif_out=str(sarif_p),
        html_out=str(html_p),
    )
    cfg = _FakeConfig()
    cfg.stash[pytest_plugin.STATE] = st

    def _fake_ask(_exe, _what, reqs, **_kw):
        op = reqs[0]["op"]
        assert reqs[0]["doc"]["schema_version"] == "findings-v1"
        return [{"ok": True, "output": f"rendered:{op}"}]

    monkeypatch.setattr(leanexe, "ask_json", _fake_ask)
    rep = _FakeReporter()
    pytest_plugin.pytest_terminal_summary(rep, cfg)
    assert sarif_p.read_text(encoding="utf-8") == "rendered:render_sarif"
    assert html_p.read_text(encoding="utf-8") == "rendered:render_html"
    assert any("1 test(s) checked" in ln for ln in rep.lines)


def test_run_pipeline_via_native_lean(tmp_path: Path) -> None:
    rec = tmp_path / "rec.jsonl"
    rec.write_text(json.dumps({"phase": "start", "pid": 1, "epoch": 0}) + "\n", encoding="utf-8")
    res = airlean.run_pipeline([], str(rec), Options(gpu=False, hazard=False))
    assert isinstance(res, airlean.Analysis)
    assert res.bugs() == []


def test_recorder_dylib_builds_and_records_subprocess(tmp_path: Path) -> None:
    dylib = recorder.ensure_built()
    assert dylib.is_file()
    out = tmp_path / "smoke.jsonl"
    env = recorder.recorder_env(out, {"MTLREC_MAX_BYTES": "999", "MTLREC_AFTER": "1"}, max_bytes=0, after=False)
    assert env["MTLREC_MAX_BYTES"] == "0"
    assert "MTLREC_AFTER" not in env
    ds = recorder.record([sys.executable, "-c", "print('ok')"], out, timeout=30)
    assert isinstance(ds, list)
    assert (tmp_path / "smoke.jsonl.meta.jsonl").is_file()
