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
LINK_RE = re.compile(r"\[[^\]]+\]\(([^)]+)\)")


def _lean_env() -> dict[str, str]:
    env = dict(os.environ)
    eb = str(Path(env["ELAN_HOME"]).expanduser() / "bin" if env.get("ELAN_HOME") else Path.home() / ".elan" / "bin")
    cur = [env["PATH"]] if env.get("PATH") else []
    pre, suf = ([eb], []) if env.get("ELAN_HOME") else ([], [eb])
    env["PATH"] = ":".join([*pre, *cur, *suf, "/opt/homebrew/bin", "/usr/local/bin"])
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


@pytest.mark.lean
@pytest.mark.slow
def test_axiom_and_statements_audit() -> None:
    env = _lean_env()
    kw = dict(cwd=LEAN_DIR, env=env, capture_output=True, text=True, timeout=300)
    build = subprocess.run(["lake", "build", "AIRLean", "airlean-bin"], **kw)
    assert build.returncode == 0, f"lake build AIRLean failed:\n{build.stdout}\n{build.stderr}"
    for script in ("AxiomAudit.lean", "StatementsAudit.lean"):
        proc = subprocess.run(["lake", "env", "lean", script], **kw)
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
        if "bases" in spec:
            actual_bases = [b.__name__ for b in obj.__mro__[1:] if b is not object]
            assert actual_bases == spec["bases"], f"{dotted}: bases got={actual_bases} want={spec['bases']}"
        if "members" in spec:
            if isinstance(obj, (set, frozenset)):
                missing = set(spec["members"]) - set(obj)
                assert not missing, f"{dotted}: missing members {sorted(missing)}"
            else:
                dc_fields = {f.name for f in dataclasses.fields(obj)} if dataclasses.is_dataclass(obj) else set()
                for member in spec["members"]:
                    assert hasattr(obj, member) or member in dc_fields, f"{dotted}: missing member {member}"
        if "params" in spec:
            params = list(inspect.signature(obj).parameters.values())
            by_name = {p.name: p for p in params}
            pos_kinds = (inspect.Parameter.POSITIONAL_ONLY, inspect.Parameter.POSITIONAL_OR_KEYWORD)
            pos_got = [p.name for p in params if p.kind in pos_kinds]
            pos_want = [p[0] for p in spec["params"] if p[1] in ("positional_only", "positional_or_keyword")]
            assert pos_got[: len(pos_want)] == pos_want, f"{dotted}: positional params got={pos_got} want={pos_want}"
            for name, kind, default in spec["params"]:
                assert name in by_name, f"{dotted}: missing param {name}"
                p, actual_kind = by_name[name], by_name[name].kind.name.lower()
                ok_kinds = ("keyword_only", "positional_or_keyword") if kind == "keyword_only" else (kind,)
                assert actual_kind in ok_kinds, f"{dotted}.{name}: kind got={actual_kind} want={kind}"
                if default is not None:
                    assert p.default is not inspect.Parameter.empty, f"{dotted}.{name}: lost default"
                    if default in ("None", "True", "False"):
                        assert repr(p.default) == default, f"{dotted}.{name}: default got={p.default!r} want={default}"
            want_names = {p[0] for p in spec["params"]}
            var_kinds = (inspect.Parameter.VAR_POSITIONAL, inspect.Parameter.VAR_KEYWORD)
            for p in params:
                if p.name not in want_names:
                    assert p.default is not inspect.Parameter.empty or p.kind in var_kinds, (
                        f"{dotted}: extra required param {p.name}"
                    )


def test_c_recorder_exports_contract() -> None:
    src = (ROOT / "airlean" / "interpose.m").read_text(encoding="utf-8")
    norm = " ".join(src.split())
    for decl in CONTRACT["c"]:
        want = f'__attribute__((visibility("default"))) {" ".join(decl.split())}'
        assert want in norm, f"missing exported C ABI declaration in interpose.m: {want}"


def test_native_lean_cli_flags_contract() -> None:
    """Every CLI command and flag in `tests/api-v1.json` is served natively by `airlean-bin cli`."""
    bin_path = leanexe.require(leanexe.PROD_BIN, "contract test")
    flag_re = re.compile(r"(?<![\w-])(--?[A-Za-z][A-Za-z0-9-]*)")
    for cmd_str, expected_flags in CONTRACT["cli"].items():
        parts = cmd_str.split()[1:]
        proc = subprocess.run([str(bin_path), "cli", *parts, "--help"], capture_output=True, text=True, timeout=30)
        assert proc.returncode == 0, f"{cmd_str} --help failed (rc={proc.returncode}): {proc.stderr}"
        assert proc.stdout.startswith(f"usage: {cmd_str} "), (
            f"{cmd_str} --help returned wrong usage banner:\n{proc.stdout[:200]}"
        )
        opts_section = proc.stdout.split("\noptions:\n", 1)[1] if "\noptions:\n" in proc.stdout else proc.stdout
        found = set(flag_re.findall(opts_section))
        missing = sorted(set(expected_flags) - found)
        assert not missing, f"{cmd_str} --help missing contract flags: {missing}\n{proc.stdout}"


def test_pytest_plugin_options_contract() -> None:
    registered: set[str] = set()
    group = type("_G", (), {"addoption": staticmethod(lambda *names, **_kw: registered.update(names))})()
    pytest_plugin.pytest_addoption(type("_P", (), {"getgroup": staticmethod(lambda *_a, **_kw: group)})())
    missing = sorted(set(CONTRACT["pytest"]) - registered)
    assert not missing, f"missing pytest options registered by pytest_addoption: {missing}"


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


@pytest.mark.parametrize("case", [pytest.param(c, id=c["id"]) for c in MANIFEST])
def test_regression_fixture_manifest_integrity(case: dict) -> None:
    """Every committed known-bug regression fixture decompresses cleanly and parses as a valid Dispatch."""
    with gzip.open(FX / case["dispatch"], "rt", encoding="utf-8") as fh:
        ds = [Dispatch.from_json(line) for line in fh if line.strip()]
    assert len(ds) >= 1 and ds[0].kernel == case["kernel"]
    for key in ("buggy_ll", "fixed_ll"):
        if key in case:
            assert b"define " in gzip.decompress((FX / case[key]).read_bytes())
    if "fixed_dispatches" in case:
        with gzip.open(FX / case["fixed_dispatches"], "rt", encoding="utf-8") as fh:
            fixed_ds = [Dispatch.from_json(line) for line in fh if line.strip()]
        assert len(fixed_ds) >= 1 and all(d.kernel == case["kernel"] for d in fixed_ds)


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
    fmt_checks = {
        "json": lambda s: "findings" in (d := json.loads(s)) and "summary" in d,
        "sarif": lambda s: (d := json.loads(s)).get("version") == "2.1.0" and isinstance(d.get("runs"), list),
        "junit": lambda s: "<testsuites" in s,
        "markdown": lambda s: s.startswith("# AIRLean Report"),
        "html": lambda s: s.startswith("<!DOCTYPE html>"),
    }
    for fmt, check in fmt_checks.items():
        r = _run_cli("analyze", str(rec), "--no-gpu", "--no-hazard", "--format", fmt)
        assert r.returncode in (0, 3), f"format={fmt} rc={r.returncode} stderr={r.stderr}\nstdout={r.stdout}"
        out = r.stdout.strip()
        assert out and check(out), f"format={fmt} unexpected output: {out[:200]}"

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

    osv_r = _run_cli("osv", "check", "--version", "mlx=0.32.4", "--json")
    assert osv_r.returncode in (0, 1), osv_r.stderr
    osv_j = json.loads(osv_r.stdout.strip().splitlines()[-1])
    assert osv_j.get("ok") is True, osv_j

    lit_r = _run_cli("hw-litmus", "--profile", "m4-pro-macos26", "--kinds", "MP", "--json")
    assert lit_r.returncode == 0, f"rc={lit_r.returncode} stdout={lit_r.stdout} stderr={lit_r.stderr}"
    lit_j = json.loads(lit_r.stdout.strip().splitlines()[-1])
    assert lit_j.get("ok") is True and "litmus_mp_" in str(lit_j.get("kernel_name", "")), lit_j

    init_dir = tmp_path / "proj"
    init_dir.mkdir()
    ri = _run_cli("init", "--dir", str(init_dir))
    assert ri.returncode == 0, ri.stderr
    assert _run_cli("wavecheck", "ping").returncode == 0


def test_metal_host_builds_and_reports_info(tmp_path: Path) -> None:
    host_bin = tmp_path / "airlean-metal-host"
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
    assert cli_data == data

    # --record isolates child stdout from JSON output and defaults MTLREC_SNAPSHOT=1 unless overridden.
    dylib = recorder.ensure_built()
    rec_out = tmp_path / "rec.jsonl"
    child_py = "import os; print('TARGET_STDOUT_NOISE'); print('SNAP=' + os.environ.get('MTLREC_SNAPSHOT', ''))"
    rec = subprocess.run(
        [str(host_bin), "--record", str(rec_out), "--dylib", str(dylib), "--", sys.executable, "-c", child_py],
        capture_output=True, text=True, timeout=30,
        env={k: v for k, v in os.environ.items() if k != "MTLREC_SNAPSHOT"},
    )
    assert rec.returncode == 0, rec.stderr
    rec_data = json.loads(rec.stdout.strip())
    assert rec_data.get("ok") is True and rec_data.get("exit_code") == 0, rec_data
    assert "TARGET_STDOUT_NOISE" in rec.stderr and "SNAP=1" in rec.stderr, rec.stderr

    rec_off = subprocess.run(
        [str(host_bin), "--record", str(rec_out), "--dylib", str(dylib), "--", sys.executable, "-c", child_py],
        capture_output=True, text=True, timeout=30,
        env={**os.environ, "MTLREC_SNAPSHOT": "0"},
    )
    assert rec_off.returncode == 0, rec_off.stderr
    rec_off_data = json.loads(rec_off.stdout.strip())
    assert rec_off_data.get("ok") is True and rec_off_data.get("exit_code") == 0, rec_off_data
    assert "SNAP=0" in rec_off.stderr, rec_off.stderr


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
    rec.write_text("", encoding="utf-8")
    (tmp_path / "rec.jsonl.meta.jsonl").write_text('{"phase":"start","pid":1,"epoch":0}\n', encoding="utf-8")
    res = airlean.run_pipeline([], str(rec), Options(gpu=False, hazard=False))
    assert isinstance(res, airlean.Analysis) and res.bugs() == []
    assert res.status.tool_failures == [] and res.status.untrusted == []
    assert errors.exit_code(res.findings, res.status) == errors.OK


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


@pytest.mark.toolchain
def test_stage_b_preserves_threadgroup_memory_and_function_constants(tmp_path: Path) -> None:
    """Stage B forwards threadgroup_memory and function_constants in both `kernel` and `analyze`."""
    src = (
        "#include <metal_stdlib>\nusing namespace metal;\n"
        "constant bool do_oob [[function_constant(0)]];\n"
        "kernel void tg_fc_k(device float* out [[buffer(0)]],\n"
        "                    threadgroup float* smem [[threadgroup(0)]],\n"
        "                    uint tid [[thread_index_in_threadgroup]],\n"
        "                    uint gid [[thread_position_in_grid]]) {\n"
        "  smem[tid] = float(tid);\n"
        "  threadgroup_barrier(mem_flags::mem_threadgroup);\n"
        "  if (do_oob) { out[gid + 64] = smem[tid]; }\n"
        "  else { out[gid] = smem[tid]; }\n"
        "}\n"
    )
    metal = tmp_path / "tg_fc.metal"
    metal.write_text(src, encoding="utf-8")

    # 1. `airlean kernel` with --tgmem and --fc (false -> clean, true -> DEFINITE oob-write)
    r_ok = _run_cli(
        "kernel", str(metal), "--kernel", "tg_fc_k", "--grid", "8", "--threadgroup", "8",
        "--tgmem", "0=128", "--fc", "0=bool:false", "--no-gpu", "--json",
    )
    assert r_ok.returncode == 0, f"expected clean with tgmem=128 & fc=false:\n{r_ok.stdout}\n{r_ok.stderr}"
    j_ok = json.loads(r_ok.stdout.strip().splitlines()[-1])
    assert j_ok.get("findings") == [], j_ok

    r_bad = _run_cli(
        "kernel", str(metal), "--kernel", "tg_fc_k", "--grid", "8", "--threadgroup", "8",
        "--tgmem", "0=128", "--fc", "0=bool:true", "--no-gpu", "--json",
    )
    assert r_bad.returncode == 1, f"expected oob-write with fc=true:\n{r_bad.stdout}\n{r_bad.stderr}"
    j_bad = json.loads(r_bad.stdout.strip().splitlines()[-1])
    assert any(f.get("kind") == "oob-write" and f.get("tier") == "definite" for f in j_bad["findings"]), j_bad

    # 2. `airlean analyze` on recorded dispatches preserves threadgroup_memory & function_constants
    import base64
    buf_b64 = base64.b64encode(b"\x00" * 64).decode("ascii")
    for do_oob, want_rc in ((False, 0), (True, 1)):
        rec = tmp_path / f"rec_{int(do_oob)}.jsonl"
        disp = {
            "seq": 1, "pid": 1, "epoch": 0, "kernel": "tg_fc_k", "source": src,
            "dispatch_kind": "threads", "grid": [8, 1, 1], "threads_per_threadgroup": [8, 1, 1],
            "threadgroups_per_grid": [1, 1, 1],
            "function_constants": {"0": {"type": "bool", "value": do_oob}},
            "threadgroup_memory": {"0": 128},
            "buffers": [{"index": 0, "length": 64, "offset": 0, "data_valid": True, "data": buf_b64}],
        }
        rec.write_text(json.dumps(disp) + "\n", encoding="utf-8")
        ra = _run_cli("analyze", str(rec), "--no-gpu", "--no-hazard", "--json")
        assert ra.returncode == want_rc, f"do_oob={do_oob}: rc={ra.returncode}\n{ra.stdout}\n{ra.stderr}"
        ja = json.loads(ra.stdout.strip().splitlines()[-1])
        if do_oob:
            assert any(f["kind"] == "oob-write" and f["tier"] == "definite" for f in ja["findings"]), ja
        else:
            assert ja["findings"] == [], ja


def test_stage_b_lint_and_seal_log_and_suspect_hiding(tmp_path: Path) -> None:
    """Static float-CAS lint emits sealed DEFINITE findings; SUSPECT is hidden unless --all is passed."""
    ll = tmp_path / "float_cas.ll"
    ll.write_text(
        "target datalayout = \"e-p:64:64:64-i32:32:32-f32:32:32\"\n"
        "define void @cas_k(float addrspace(1)* %out) {\n"
        "entry:\n"
        "  %exp = alloca float, align 4\n"
        "  store float 0.0, float* %exp, align 4\n"
        "  %old = call float @air.atomic.global.cmpxchg.weak.f32(float addrspace(1)* %out, float* %exp, float 1.0)\n"
        "  %cmp = fcmp oeq float %old, 0.0\n"
        "  br i1 %cmp, label %done, label %done\n"
        "done:\n"
        "  ret void\n"
        "}\n"
        "!air.kernel = !{!0}\n"
        "!0 = !{void (float addrspace(1)*)* @cas_k, !1, !2}\n"
        "!1 = !{}\n"
        "!2 = !{!3}\n"
        "!3 = !{i32 0, !\"air.buffer\", !\"air.location_index\", i32 0, i32 1, !\"air.read_write\", !\"air.address_space\", i32 1, !\"air.arg_type_size\", i32 4, !\"air.arg_type_align_size\", i32 4, !\"air.arg_type_name\", !\"float\", !\"air.arg_name\", !\"out\"}\n",
        encoding="utf-8",
    )
    seal_log = tmp_path / "seals.jsonl"
    bin_path = leanexe.require(leanexe.PROD_BIN, "lint + seal test")
    env = dict(os.environ, AIRLEAN_SEAL_LOG=str(seal_log))
    proc = subprocess.run(
        [str(bin_path), "cli", "kernel", str(ll), "--kernel", "cas_k", "--no-gpu", "--no-sem", "--json"],
        capture_output=True, text=True, timeout=60, env=env,
    )
    assert proc.returncode == 1, f"expected rc=1 for float-cas-compare:\n{proc.stdout}\n{proc.stderr}"
    doc = json.loads(proc.stdout.strip().splitlines()[-1])
    assert any(f["kind"] == "float-cas-compare" and f["tier"] == "definite" for f in doc["findings"]), doc
    seals = [json.loads(line) for line in seal_log.read_text(encoding="utf-8").splitlines() if line.strip()]
    assert any(s.get("decider") == "verdictcheck" and s.get("source") == "lint" for s in seals), seals

    # Verify via verdictcheck verify_seals that the emitted findings pass independent Lean seal verification
    vc = leanexe.ask_json(
        "verdictcheck", "verdictcheck",
        [{"op": "verify_seals", "seal_log": str(seal_log), "findings": doc["findings"]}],
    )[0]
    assert vc.get("ok") is True and vc.get("unsealed") == [], vc

    # Verify default text output hides SUSPECT unless --all is passed (Apple code finding is capped to SUSPECT)
    rec = tmp_path / "apple_rec.jsonl"
    rec.write_text(json.dumps({
        "seq": 1, "pid": 1, "epoch": 0, "kernel": "cas_k",
        "library": "/System/Library/Frameworks/Metal.framework/fake.ll",
        "dispatch_kind": "threads", "grid": [1, 1, 1], "threads_per_threadgroup": [1, 1, 1],
        "threadgroups_per_grid": [1, 1, 1], "buffers": [],
    }) + "\n", encoding="utf-8")
    # Also test a valid recording with a SUSPECT finding via unverified/generated data
    sus_metal = (
        "#include <metal_stdlib>\nusing namespace metal;\n"
        "kernel void sus_k(device const int* idx [[buffer(0)]], device int* out [[buffer(1)]],\n"
        "                  uint gid [[thread_position_in_grid]]) {\n"
        "  out[idx[gid]] = 1;\n"
        "}\n"
    )
    sus_rec = tmp_path / "sus.jsonl"
    sus_rec.write_text(json.dumps({
        "seq": 1, "pid": 1, "epoch": 0, "kernel": "sus_k", "source": sus_metal,
        "dispatch_kind": "threads", "grid": [4, 1, 1], "threads_per_threadgroup": [4, 1, 1],
        "threadgroups_per_grid": [1, 1, 1],
        "buffers": [
            {"index": 0, "length": 16, "offset": 0, "valid": False},
            {"index": 1, "length": 16, "offset": 0, "valid": True, "data_b64": "AAAAAAAAAAAAAAAAAAAAAA=="},
        ],
    }) + "\n", encoding="utf-8")
    r_def = _run_cli("analyze", str(sus_rec), "--no-gpu", "--no-hazard")
    assert r_def.returncode == 0, f"{r_def.stdout}\n{r_def.stderr}"
    assert "[SUSPECT]" not in r_def.stdout, r_def.stdout
    assert "suspect finding(s) hidden" in r_def.stdout, r_def.stdout
    r_all = _run_cli("analyze", str(sus_rec), "--no-gpu", "--no-hazard", "--all")
    assert r_all.returncode == 0, f"{r_all.stdout}\n{r_all.stderr}"
    assert "[SUSPECT]" in r_all.stdout, r_all.stdout


@pytest.mark.toolchain
def test_stage_a_not_run_when_no_gpu(tmp_path: Path) -> None:
    """When GPU execution is disabled, Stage A must report `not_run`, never fake `passed`."""
    ok = tmp_path / "ok.metal"
    ok.write_text(
        "#include <metal_stdlib>\nusing namespace metal;\n"
        "kernel void ok_k(device int* out [[buffer(0)]], uint gid [[thread_position_in_grid]]) {\n"
        "  out[gid] = int(gid);\n"
        "}\n",
        encoding="utf-8",
    )
    bin_path = leanexe.require(leanexe.PROD_BIN, "stage A no-gpu test")
    env = dict(os.environ, AIRLEAN_NO_GPU="1")
    rk = subprocess.run(
        [str(bin_path), "cli", "kernel", str(ok), "--kernel", "ok_k", "--grid", "8", "--threadgroup", "8", "--no-sem", "--json"],
        capture_output=True, text=True, timeout=60, env=env,
    )
    jk = json.loads(rk.stdout.strip().splitlines()[-1])
    assert jk["checks"]["stage_a"] == "not_run", jk

    import base64
    rec = tmp_path / "ok.jsonl"
    rec.write_text(json.dumps({
        "seq": 1, "pid": 1, "epoch": 0, "kernel": "ok_k", "source": ok.read_text(encoding="utf-8"),
        "dispatch_kind": "threads", "grid": [8, 1, 1], "threads_per_threadgroup": [8, 1, 1],
        "threadgroups_per_grid": [1, 1, 1],
        "buffers": [{"index": 0, "length": 32, "offset": 0, "data_valid": True, "data": base64.b64encode(b"\x00" * 32).decode("ascii")}],
    }) + "\n", encoding="utf-8")
    ra = subprocess.run(
        [str(bin_path), "cli", "analyze", str(rec), "--no-sem", "--no-hazard", "--json"],
        capture_output=True, text=True, timeout=60, env=env,
    )
    ja = json.loads(ra.stdout.strip().splitlines()[-1])
    assert ja["checks"]["stage_a"] == "not_run", ja


@pytest.mark.gpu
@pytest.mark.toolchain
def test_stage_a_gpu_catches_oob_without_stage_b_and_runs_diffexec(tmp_path: Path) -> None:
    """Real Apple Silicon GPU Stage A catches device OOB under --no-sem, and Stage D --diffexec runs."""
    import base64
    buggy_src = (
        "#include <metal_stdlib>\nusing namespace metal;\n"
        "kernel void oob_k(device int* out [[buffer(0)]], uint gid [[thread_position_in_grid]]) {\n"
        "  out[gid + 64] = int(gid);\n"
        "}\n"
    )
    ok_src = (
        "#include <metal_stdlib>\nusing namespace metal;\n"
        "kernel void ok_k(device int* out [[buffer(0)]], uint gid [[thread_position_in_grid]]) {\n"
        "  out[gid] = int(gid) + 7;\n"
        "}\n"
    )
    buggy = tmp_path / "oob.metal"
    buggy.write_text(buggy_src, encoding="utf-8")
    ok = tmp_path / "ok.metal"
    ok.write_text(ok_src, encoding="utf-8")

    # 1. `airlean kernel --no-sem` catches real GPU OOB
    r1 = _run_cli("kernel", str(buggy), "--kernel", "oob_k", "--grid", "8", "--threadgroup", "8", "--no-sem", "--json")
    assert r1.returncode == 1, f"expected rc=1:\n{r1.stdout}\n{r1.stderr}"
    j1 = json.loads(r1.stdout.strip().splitlines()[-1])
    assert j1["checks"]["stage_a"] == "failed", j1
    assert any(f["tier"] == "confirmed" and f["kind"] == "oob-write" and f["source"] == "gpu-validation" for f in j1["findings"]), j1

    # 2. `airlean analyze --no-sem` catches real GPU OOB from a recorded dispatch
    z32 = base64.b64encode(b"\x00" * 32).decode("ascii")
    oob_rec = tmp_path / "oob.jsonl"
    oob_rec.write_text(json.dumps({
        "seq": 1, "pid": 1, "epoch": 0, "kernel": "oob_k", "source": buggy_src,
        "dispatch_kind": "threads", "grid": [8, 1, 1], "threads_per_threadgroup": [8, 1, 1],
        "threadgroups_per_grid": [1, 1, 1],
        "buffers": [{"index": 0, "length": 32, "offset": 0, "data_valid": True, "data": z32}],
    }) + "\n", encoding="utf-8")
    r2 = _run_cli("analyze", str(oob_rec), "--no-sem", "--no-hazard", "--json")
    assert r2.returncode == 1, f"expected rc=1:\n{r2.stdout}\n{r2.stderr}"
    j2 = json.loads(r2.stdout.strip().splitlines()[-1])
    assert j2["checks"]["stage_a"] == "failed", j2
    assert any(f["tier"] == "confirmed" and f["kind"] == "oob-write" and f["source"] == "gpu-validation" for f in j2["findings"]), j2

    # 3. `airlean kernel --diffexec` runs Stage A + Stage B + Stage D cleanly
    r3 = _run_cli("kernel", str(ok), "--kernel", "ok_k", "--grid", "8", "--threadgroup", "8", "--diffexec", "--json")
    assert r3.returncode == 0, f"expected rc=0:\n{r3.stdout}\n{r3.stderr}"
    j3 = json.loads(r3.stdout.strip().splitlines()[-1])
    assert j3["checks"]["stage_a"] == "passed" and j3["checks"]["stage_b"] == "passed" and j3["checks"]["stage_d"] == "passed", j3
    assert j3["gpu_replay"]["diffexec_compared"] == 1, j3

    # 4. `airlean analyze --diffexec` runs Stage A + Stage B + Stage D cleanly on a recording
    ok_rec = tmp_path / "ok.jsonl"
    ok_rec.write_text(json.dumps({
        "seq": 1, "pid": 1, "epoch": 0, "kernel": "ok_k", "source": ok_src,
        "dispatch_kind": "threads", "grid": [8, 1, 1], "threads_per_threadgroup": [8, 1, 1],
        "threadgroups_per_grid": [1, 1, 1],
        "buffers": [{"index": 0, "length": 32, "offset": 0, "data_valid": True, "data": z32}],
    }) + "\n", encoding="utf-8")
    r4 = _run_cli("analyze", str(ok_rec), "--diffexec", "--no-hazard", "--json")
    assert r4.returncode == 0, f"expected rc=0:\n{r4.stdout}\n{r4.stderr}"
    j4 = json.loads(r4.stdout.strip().splitlines()[-1])
    assert j4["checks"]["stage_a"] == "passed" and j4["checks"]["stage_b"] == "passed" and j4["checks"]["stage_d"] == "passed", j4


def test_native_cli_commands_implemented_no_stubs(tmp_path: Path) -> None:
    """Every previously stubbed CLI command (`diagnose`, `perf`, `stream`, `export`, `report-fp`, `rec pack/unpack/rotate`) works natively."""
    rec = tmp_path / "sample.jsonl"
    disp = {
        "seq": 1, "pid": 1, "epoch": 0, "kernel": "my_kernel",
        "source": "kernel void my_kernel() {}",
        "dispatch_kind": "threads", "grid": [16, 1, 1], "threads_per_threadgroup": [16, 1, 1],
        "threadgroups_per_grid": [1, 1, 1], "buffers": [],
    }
    rec.write_text(json.dumps(disp) + "\n", encoding="utf-8")
    (tmp_path / "sample.jsonl.meta.jsonl").write_text('{"phase":"start","pid":1,"epoch":0}\n', encoding="utf-8")

    # diagnose
    rd = _run_cli("diagnose", str(rec), "--json")
    assert rd.returncode == 0, rd.stderr
    assert "not yet implemented" not in (rd.stdout + rd.stderr)
    jd = json.loads(rd.stdout.strip().splitlines()[-1])
    assert jd["ok"] is True and jd["unique_kernels"] == 1, jd

    # perf & perf diff
    rp = _run_cli("perf", str(rec), "--json")
    assert rp.returncode == 0, rp.stderr
    assert json.loads(rp.stdout.strip().splitlines()[-1])["ok"] is True
    rpd = _run_cli("perf", "diff", str(rec), str(rec), "--json")
    assert rpd.returncode == 0, rpd.stderr
    assert json.loads(rpd.stdout.strip().splitlines()[-1])["ok"] is True

    # stream --once
    stream_dir = tmp_path / "stream_segs"
    stream_dir.mkdir()
    (stream_dir / "seg1.jsonl").write_text("", encoding="utf-8")
    rs = _run_cli("stream", str(stream_dir), "--once", "--no-gpu", "--no-hazard", "--json")
    assert rs.returncode in (0, 3), f"{rs.stdout}\n{rs.stderr}"
    js = json.loads(rs.stdout.strip().splitlines()[-1])
    assert js["ok"] is True and js["processed"] == 1, js

    # export & report-fp
    exp_dir = tmp_path / "repro_bundle"
    re_ = _run_cli("export", str(rec), "--out", str(exp_dir))
    assert re_.returncode == 0, re_.stderr
    assert (exp_dir / "recording.jsonl").is_file() and (exp_dir / "manifest.json").is_file() and (exp_dir / "repro.sh").is_file()

    fp_dir = tmp_path / "fp_bundle"
    rfp = _run_cli("report-fp", str(rec), "--out", str(fp_dir))
    assert rfp.returncode == 0, rfp.stderr
    assert (fp_dir / "recording.jsonl").is_file() and (fp_dir / "manifest.json").is_file()

    # rec pack & rec unpack (roundtrip + safe extraction)
    pack_tar = tmp_path / "packed.tar.gz"
    rpk = _run_cli("rec", "pack", str(rec), "--out", str(pack_tar))
    assert rpk.returncode == 0 and pack_tar.is_file(), f"{rpk.stdout}\n{rpk.stderr}"
    unpack_dir = tmp_path / "unpacked"
    rup = _run_cli("rec", "unpack", str(pack_tar), "--out", str(unpack_dir))
    assert rup.returncode == 0 and (unpack_dir / "sample.jsonl").is_file(), f"{rup.stdout}\n{rup.stderr}"

    # rec rotate validates PID natively (no stub message)
    rrot = _run_cli("rec", "rotate", "not_a_pid")
    assert rrot.returncode == 2
    assert "not yet implemented" not in (rrot.stdout + rrot.stderr)


@pytest.mark.toolchain
def test_native_fuzz_standalone_kernel_catches_oob_and_clean_passes(tmp_path: Path) -> None:
    """`airlean fuzz FILE.metal` catches adversarial-input OOB and passes clean kernels cleanly."""
    buggy = tmp_path / "fuzz_oob.metal"
    buggy.write_text(
        "#include <metal_stdlib>\nusing namespace metal;\n"
        "kernel void fz_bug(device const int* idx [[buffer(0)]], device int* out [[buffer(1)]],\n"
        "                   uint gid [[thread_position_in_grid]]) {\n"
        "  int k = idx[gid];\n"
        "  if (k == 32) { out[gid + 64] = k; }\n"
        "}\n",
        encoding="utf-8",
    )
    clean = tmp_path / "fuzz_ok.metal"
    clean.write_text(
        "#include <metal_stdlib>\nusing namespace metal;\n"
        "kernel void fz_ok(device const float* inp [[buffer(0)]], device float* out [[buffer(1)]],\n"
        "                  uint gid [[thread_position_in_grid]]) {\n"
        "  out[gid] = inp[gid] + 1.0f;\n"
        "}\n",
        encoding="utf-8",
    )
    rb = _run_cli("fuzz", str(buggy), "--kernel", "fz_bug", "--grid", "8", "--threadgroup", "8", "--trials", "3", "--no-gpu", "--json")
    assert rb.returncode == 1, f"expected rc=1 on adversarial k==32 OOB:\n{rb.stdout}\n{rb.stderr}"
    jb = json.loads(rb.stdout.strip().splitlines()[-1])
    assert any(f["kind"] == "oob-write" and f["tier"] == "definite" for f in jb["findings"]), jb

    rc = _run_cli("fuzz", str(clean), "--kernel", "fz_ok", "--grid", "8", "--threadgroup", "8", "--trials", "3", "--no-gpu", "--json")
    assert rc.returncode == 0, f"expected clean rc=0:\n{rc.stdout}\n{rc.stderr}"
    jc = json.loads(rc.stdout.strip().splitlines()[-1])
    assert jc["ok"] is True and jc["trials_run"] == 3 and jc["findings"] == [], jc
