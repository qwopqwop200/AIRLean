"""Unified E2E, contract, Lean native-suite, CLI, Metal host, SDK, and hygiene tests."""
from __future__ import annotations

import dataclasses
import gzip
import hashlib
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
    """All 16 compiled native Lean 4 suites pass."""
    test_bin = leanexe.path(leanexe.TEST_BIN)
    assert test_bin.is_file(), f"missing {test_bin}"
    proc = subprocess.run([str(test_bin), "native-suite"], capture_output=True, text=True, timeout=60)
    assert proc.returncode == 0, f"native-suite failed:\n{proc.stdout}\n{proc.stderr}"
    assert "native-suite: 16/16 passed" in proc.stdout, proc.stdout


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
    st = subprocess.run(
        [sys.executable, str(ROOT / "scripts" / "audit.py"), "--statements-toml"],
        cwd=ROOT, env=env, capture_output=True, text=True, timeout=300,
    )
    assert st.returncode == 0, f"audit --statements-toml failed:\n{st.stdout}\n{st.stderr}"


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
    srcs = sorted((ROOT / "airlean" / "interpose").glob("*.m"))
    assert srcs, "missing airlean/interpose/*.m"
    src = "\n".join(p.read_text(encoding="utf-8") for p in srcs)
    norm = " ".join(src.split())
    for decl in CONTRACT["c"]:
        want = f'__attribute__((visibility("default"))) {" ".join(decl.split())}'
        assert want in norm, f"missing exported C ABI declaration in airlean/interpose/: {want}"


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
    rb = _run_cli(
        "kernel", str(buggy), "--kernel", "oob_k", "--grid", "8", "--threadgroup", "8",
        "--buffer-sizes", "64", "--no-gpu", "--json",
    )
    assert rb.returncode == 1, f"expected rc=1 for buggy kernel:\n{rb.stdout}\n{rb.stderr}"
    jb = json.loads(rb.stdout.strip().splitlines()[-1])
    assert any(f.get("kind") == "oob-write" for f in (jb.get("findings") or [])), jb

    rf = _run_cli(
        "kernel", str(fixed), "--kernel", "ok_k", "--grid", "4", "--threadgroup", "4",
        "--buffer-sizes", "64", "--no-gpu", "--json",
    )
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
        r = _run_cli("analyze", str(rec), "--allow-empty", "--no-gpu", "--no-hazard", "--format", fmt)
        assert r.returncode == 0, f"format={fmt} rc={r.returncode} stderr={r.stderr}\nstdout={r.stdout}"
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


def test_native_core_utility_commands(tmp_path: Path) -> None:
    doc_r = _run_cli("doctor", "--json")
    doc_j = json.loads(doc_r.stdout.strip().splitlines()[-1])
    assert doc_r.returncode == (0 if doc_j.get("ok") else 1), f"rc={doc_r.returncode} doc={doc_j}\n{doc_r.stderr}"
    checks = doc_j.get("checks")
    assert isinstance(checks, dict), doc_j
    for key in ("metal_host", "metal_compiler", "recorder_dylib"):
        assert key in checks, f"doctor missing check {key!r}: {doc_j}"

    init_dir = tmp_path / "proj"
    init_dir.mkdir()
    ri = _run_cli("init", "--dir", str(init_dir))
    assert ri.returncode == 0, ri.stderr
    assert (init_dir / ".airlean.toml").is_file()

    # Deleted v1 Wave/Prove/OSV commands must be rejected cleanly by the parser (exit 2)
    for removed_cmd in ("osv", "hw-litmus", "wavecheck", "prove", "verify-opt"):
        rr = _run_cli(removed_cmd)
        assert rr.returncode == 2, f"expected removed command {removed_cmd!r} to exit 2, got {rr.returncode}"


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
        assert reqs[0]["doc"]["schema_version"] == 1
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
    assert res.status.tool_failures == [] and res.status.untrusted == ["no launches analysed"]
    assert errors.exit_code(res.findings, res.status) == errors.UNTRUSTED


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
        "--buffer-sizes", "64", "--tgmem", "0=128", "--fc", "0=bool:false", "--no-gpu", "--json",
    )
    assert r_ok.returncode == 0, f"expected clean with tgmem=128 & fc=false:\n{r_ok.stdout}\n{r_ok.stderr}"
    j_ok = json.loads(r_ok.stdout.strip().splitlines()[-1])
    assert j_ok.get("findings") == [], j_ok

    r_bad = _run_cli(
        "kernel", str(metal), "--kernel", "tg_fc_k", "--grid", "8", "--threadgroup", "8",
        "--buffer-sizes", "64", "--tgmem", "0=128", "--fc", "0=bool:true", "--no-gpu", "--json",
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

    # Verify default text output hides SUSPECT unless --all is passed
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
    assert rk.returncode == 0, f"{rk.stdout}\n{rk.stderr}"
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
    assert ra.returncode == 0, f"{ra.stdout}\n{ra.stderr}"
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

    # 1. `airlean kernel --no-sem` catches real GPU OOB (explicit --buffer-sizes for Zero-FP CONFIRMED)
    r1 = _run_cli(
        "kernel", str(buggy), "--kernel", "oob_k", "--grid", "8", "--threadgroup", "8",
        "--buffer-sizes", "32", "--no-sem", "--json",
    )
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
    r3 = _run_cli(
        "kernel", str(ok), "--kernel", "ok_k", "--grid", "8", "--threadgroup", "8",
        "--buffer-sizes", "32", "--diffexec", "--json",
    )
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

    # perf & perf diff (requires explicit .perf.jsonl sidecar)
    (tmp_path / "sample.jsonl.perf.jsonl").write_text(
        json.dumps({"kind": "gpu_time", "kernel": "my_kernel", "ns": 1000}) + "\n",
        encoding="utf-8",
    )
    rp = _run_cli("perf", str(rec), "--json")
    assert rp.returncode == 0, rp.stderr
    assert json.loads(rp.stdout.strip().splitlines()[-1])["ok"] is True
    rpd = _run_cli("perf", "diff", str(rec), str(rec), "--json")
    assert rpd.returncode == 0, rpd.stderr
    assert json.loads(rpd.stdout.strip().splitlines()[-1])["ok"] is True

    # stream (single-pass analysis of segments in directory)
    import base64

    stream_dir = tmp_path / "stream_segs"
    stream_dir.mkdir()
    clean_disp = {
        "seq": 1, "pid": 1, "epoch": 0, "kernel": "seg_ok",
        "source": (
            "#include <metal_stdlib>\nusing namespace metal;\n"
            "kernel void seg_ok(device int* out [[buffer(0)]], uint gid [[thread_position_in_grid]]) {\n"
            "  out[gid] = int(gid);\n"
            "}\n"
        ),
        "dispatch_kind": "threads", "grid": [4, 1, 1], "threads_per_threadgroup": [4, 1, 1],
        "threadgroups_per_grid": [1, 1, 1],
        "buffers": [{"index": 0, "length": 16, "offset": 0, "data_valid": True,
                     "data": base64.b64encode(bytes(16)).decode("ascii")}],
    }
    (stream_dir / "seg1.jsonl").write_text(json.dumps(clean_disp) + "\n", encoding="utf-8")
    (stream_dir / "seg1.jsonl.meta.jsonl").write_text('{"phase":"exit","pid":1,"epoch":0}\n', encoding="utf-8")
    rs = _run_cli("stream", str(stream_dir), "--no-gpu", "--no-hazard", "--json")
    assert rs.returncode == 0, f"{rs.stdout}\n{rs.stderr}"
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


def test_section_c_independent_aircheck_seal_on_oob_and_race(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    """Section C / trust boundary: Stage B DEFINITE cross-SIMD-group missing-barrier race emits
    real `airlean-check` witness-replay seals in AIRLEAN_SEAL_LOG, while the fixed barrier is clean
    and a single-SIMD-group (16-thread) access stays SUSPECT."""
    race_buggy = tmp_path / "race_buggy.metal"
    race_buggy.write_text(
        "#include <metal_stdlib>\nusing namespace metal;\n"
        "kernel void tg_race(device int* out [[buffer(0)]], uint lid [[thread_position_in_threadgroup]]) {\n"
        "  threadgroup int s[64];\n"
        "  s[lid] = int(lid) + 1;\n"
        "  out[lid] = s[63 - lid];\n"
        "}\n",
        encoding="utf-8",
    )
    race_fixed = tmp_path / "race_fixed.metal"
    race_fixed.write_text(
        "#include <metal_stdlib>\nusing namespace metal;\n"
        "kernel void tg_race_ok(device int* out [[buffer(0)]], uint lid [[thread_position_in_threadgroup]]) {\n"
        "  threadgroup int s[64];\n"
        "  s[lid] = int(lid) + 1;\n"
        "  threadgroup_barrier(mem_flags::mem_threadgroup);\n"
        "  out[lid] = s[63 - lid];\n"
        "}\n",
        encoding="utf-8",
    )
    seal_log = tmp_path / "seals.jsonl"
    monkeypatch.setenv("AIRLEAN_SEAL_LOG", str(seal_log))
    rb = _run_cli("kernel", str(race_buggy), "--kernel", "tg_race", "--grid", "64", "--threadgroup", "64", "--no-gpu", "--json")
    assert rb.returncode == 1, f"expected DEFINITE race rc=1:\n{rb.stdout}\n{rb.stderr}"
    jb = json.loads(rb.stdout.strip().splitlines()[-1])
    assert any(f["kind"] == "race" and f["tier"] == "definite" for f in jb["findings"]), jb
    seals = [json.loads(line) for line in seal_log.read_text(encoding="utf-8").splitlines() if line.strip()]
    assert any(s.get("decider") == "airlean-check" and s.get("kind") == "race" and s.get("tier") == "definite" for s in seals), seals

    rf = _run_cli("kernel", str(race_fixed), "--kernel", "tg_race_ok", "--grid", "64", "--threadgroup", "64", "--no-gpu", "--json")
    assert rf.returncode == 0, f"expected clean rc=0 after adding barrier:\n{rf.stdout}\n{rf.stderr}"
    assert json.loads(rf.stdout.strip().splitlines()[-1])["findings"] == []

    race_16 = tmp_path / "race_16.metal"
    race_16.write_text(
        "#include <metal_stdlib>\nusing namespace metal;\n"
        "kernel void tg_race_16(device int* out [[buffer(0)]], uint lid [[thread_position_in_threadgroup]]) {\n"
        "  threadgroup int s[64];\n"
        "  s[lid] = int(lid) + 1;\n"
        "  out[lid] = s[15 - lid];\n"
        "}\n",
        encoding="utf-8",
    )
    r16 = _run_cli("kernel", str(race_16), "--kernel", "tg_race_16", "--grid", "16", "--threadgroup", "16", "--no-gpu", "--json")
    assert r16.returncode == 0, f"single-SIMD-group 16-thread access must stay SUSPECT (exit 0):\n{r16.stdout}\n{r16.stderr}"
    j16 = json.loads(r16.stdout.strip().splitlines()[-1])
    assert j16["findings"] and all(f["tier"] == "suspect" for f in j16["findings"]), j16


def test_section_c_same_value_write_write_and_alloca_oob_pairs(tmp_path: Path) -> None:
    """Section C regressions: same-value WAW is not a DEFINITE race (different-value cross-SIMD WAW is),
    and thread-local alloca OOB (MLX #4772 class) is DEFINITE while bounded indexing is clean."""
    same_waw = tmp_path / "same_waw.metal"
    same_waw.write_text(
        "#include <metal_stdlib>\nusing namespace metal;\n"
        "kernel void same_waw(device int* out [[buffer(0)]], uint gid [[thread_position_in_grid]]) {\n"
        "  if (gid < 64) out[0] = 42;\n"
        "}\n",
        encoding="utf-8",
    )
    diff_waw = tmp_path / "diff_waw.metal"
    diff_waw.write_text(
        "#include <metal_stdlib>\nusing namespace metal;\n"
        "kernel void diff_waw(device int* out [[buffer(0)]], uint gid [[thread_position_in_grid]]) {\n"
        "  if (gid < 64) out[0] = int(gid);\n"
        "}\n",
        encoding="utf-8",
    )
    alloca_bug = tmp_path / "alloca_bug.metal"
    alloca_bug.write_text(
        "#include <metal_stdlib>\nusing namespace metal;\n"
        "kernel void alloca_bug(device float* out [[buffer(0)]], uint gid [[thread_position_in_grid]]) {\n"
        "  float tmp[4];\n"
        "  for (uint i = 0; i < 4; i++) tmp[i] = float(i);\n"
        "  tmp[gid] = float(gid);\n"
        "  out[gid] = tmp[gid & 3];\n"
        "}\n",
        encoding="utf-8",
    )
    alloca_ok = tmp_path / "alloca_ok.metal"
    alloca_ok.write_text(
        "#include <metal_stdlib>\nusing namespace metal;\n"
        "kernel void alloca_ok(device float* out [[buffer(0)]], uint gid [[thread_position_in_grid]]) {\n"
        "  float tmp[4];\n"
        "  for (uint i = 0; i < 4; i++) tmp[i] = float(i);\n"
        "  tmp[gid & 3] = float(gid);\n"
        "  out[gid] = tmp[gid & 3];\n"
        "}\n",
        encoding="utf-8",
    )
    r_same = _run_cli("kernel", str(same_waw), "--grid", "64", "--threadgroup", "64", "--no-gpu", "--json")
    assert r_same.returncode == 0, f"same-value WAW must not be DEFINITE:\n{r_same.stdout}\n{r_same.stderr}"
    r_diff = _run_cli("kernel", str(diff_waw), "--grid", "64", "--threadgroup", "64", "--no-gpu", "--json")
    assert r_diff.returncode == 1, f"different-value WAW must be DEFINITE race:\n{r_diff.stdout}\n{r_diff.stderr}"
    assert any(f["kind"] == "race" and f["tier"] == "definite" for f in json.loads(r_diff.stdout.strip().splitlines()[-1])["findings"])

    r_ab = _run_cli("kernel", str(alloca_bug), "--grid", "8", "--threadgroup", "8", "--no-gpu", "--json")
    assert r_ab.returncode == 1, f"alloca OOB must be DEFINITE:\n{r_ab.stdout}\n{r_ab.stderr}"
    assert any(f["kind"] == "oob-write" and f["tier"] == "definite" for f in json.loads(r_ab.stdout.strip().splitlines()[-1])["findings"])
    r_ao = _run_cli("kernel", str(alloca_ok), "--grid", "8", "--threadgroup", "8", "--no-gpu", "--json")
    assert r_ao.returncode == 0, f"bounded alloca must be clean:\n{r_ao.stdout}\n{r_ao.stderr}"


def test_section_c_negative_stride_offset_data_before_and_zero_grid(tmp_path: Path) -> None:
    """Section C rows 17, 27 & 28: negative-stride read before a nonzero binding offset is clean
    when `offset` + `alloc_length` + `data_before` are recorded (Stage B), OOB at offset=0, and
    disabled function-constant bindings do not false-positive."""
    import base64
    import struct

    neg_src = (
        "#include <metal_stdlib>\nusing namespace metal;\n"
        "kernel void neg_read(device const int* in_view [[buffer(0)]], device int* out [[buffer(1)]],\n"
        "                     uint gid [[thread_position_in_grid]]) {\n"
        "  out[gid] = in_view[-int(gid) - 1];\n"
        "}\n"
    )
    before_bytes = struct.pack("<4i", 10, 20, 30, 40)
    tail_bytes = struct.pack("<4i", 1, 2, 3, 4)

    def _write_rec(path: Path, *, offset: int, alloc_len: int, include_before: bool, grid: list[int]) -> None:
        buf0: dict[str, object] = {
            "index": 0, "length": 16, "offset": offset, "alloc_length": alloc_len,
            "buffer_id": "b_neg", "data_valid": True, "data": base64.b64encode(tail_bytes).decode(),
        }
        if include_before:
            buf0["data_before"] = base64.b64encode(before_bytes).decode()
        rec = {
            "seq": 0, "pid": 1, "epoch": 0, "kernel": "neg_read", "library_kind": "source",
            "source": neg_src, "dispatch_kind": "threads", "grid": grid, "threads_per_threadgroup": [4, 1, 1],
            "buffers": [
                buf0,
                {"index": 1, "length": 16, "offset": 0, "alloc_length": 16, "buffer_id": "b_out",
                 "data_valid": True, "data": base64.b64encode(bytes(16)).decode()},
            ],
        }
        path.write_text(json.dumps(rec) + "\n", encoding="utf-8")

    rec_ok = tmp_path / "neg_ok.jsonl"
    _write_rec(rec_ok, offset=16, alloc_len=32, include_before=True, grid=[4, 1, 1])
    r_ok = _run_cli("analyze", str(rec_ok), "--no-gpu", "--json")
    assert r_ok.returncode == 0, f"negative-stride read inside data_before must be clean:\n{r_ok.stdout}\n{r_ok.stderr}"
    assert json.loads(r_ok.stdout)["findings"] == []

    rec_oob = tmp_path / "neg_oob.jsonl"
    _write_rec(rec_oob, offset=0, alloc_len=16, include_before=False, grid=[4, 1, 1])
    r_oob = _run_cli("analyze", str(rec_oob), "--no-gpu", "--json")
    assert r_oob.returncode == 1, f"negative-stride read at offset=0 must be DEFINITE OOB:\n{r_oob.stdout}\n{r_oob.stderr}"
    assert any(f["kind"] == "oob-read" and f["tier"] == "definite" for f in json.loads(r_oob.stdout)["findings"])

    # Disabled function constant stale binding (Section C row 2 & 22)
    fc_src = (
        "#include <metal_stdlib>\nusing namespace metal;\n"
        "constant bool use_aux [[function_constant(0)]];\n"
        "kernel void fc_opt(device int* out [[buffer(0)]],\n"
        "                   device const int* aux [[buffer(1), function_constant(use_aux)]],\n"
        "                   uint gid [[thread_position_in_grid]]) {\n"
        "  out[gid] = use_aux ? aux[gid + 32] : int(gid);\n"
        "}\n"
    )
    rec_fc = tmp_path / "fc_disabled.jsonl"
    rec_fc.write_text(json.dumps({
        "seq": 0, "pid": 1, "epoch": 0, "kernel": "fc_opt", "library_kind": "source",
        "source": fc_src, "dispatch_kind": "threads", "grid": [4, 1, 1], "threads_per_threadgroup": [4, 1, 1],
        "function_constants": {"0": {"type": "bool", "value": False}},
        "buffers": [
            {"index": 0, "length": 16, "offset": 0, "buffer_id": "b0", "data_valid": True, "data": base64.b64encode(bytes(16)).decode()},
            {"index": 1, "length": 4, "offset": 0, "buffer_id": "b_stale", "data_valid": True, "data": base64.b64encode(bytes(4)).decode()},
        ],
    }) + "\n", encoding="utf-8")
    r_fc = _run_cli("analyze", str(rec_fc), "--no-gpu", "--json")
    assert r_fc.returncode == 0, f"disabled function-constant stale binding must be clean:\n{r_fc.stdout}\n{r_fc.stderr}"

    rec_zero = tmp_path / "zero_grid.jsonl"
    _write_rec(rec_zero, offset=0, alloc_len=16, include_before=False, grid=[0, 1, 1])
    r_zero = _run_cli("analyze", str(rec_zero), "--no-gpu", "--json")
    assert r_zero.returncode == 0, f"zero-grid dispatch must not false-positive:\n{r_zero.stdout}\n{r_zero.stderr}"
    assert json.loads(r_zero.stdout)["findings"] == []


@pytest.mark.gpu
def test_section_c_stage_a_offset_stale_snapshot_and_pointer_fixups(tmp_path: Path) -> None:
    """Section C Stage A GPU regressions:
    1. Negative-stride read inside `offset` + `data_before` replays cleanly on GPU (0 FP).
    2. Stale/invalid snapshot (`data_valid: false`) caps GPU OOB to SUSPECT (exit 0, never CONFIRMED).
    3. Valid `pointer_fixups` rewrite live replay `gpuAddress` so pointer dereference replays cleanly."""
    import base64
    import struct

    # 1. Negative-stride read before offset=16 with data_before on real GPU
    neg_src = (
        "#include <metal_stdlib>\nusing namespace metal;\n"
        "kernel void neg_gpu(device const int* in_view [[buffer(0)]], device int* out [[buffer(1)]],\n"
        "                    uint gid [[thread_position_in_grid]]) {\n"
        "  out[gid] = in_view[-int(gid) - 1];\n"
        "}\n"
    )
    rec_neg = tmp_path / "stage_a_neg.jsonl"
    rec_neg.write_text(json.dumps({
        "seq": 0, "pid": 1, "epoch": 0, "kernel": "neg_gpu", "library_kind": "source",
        "source": neg_src, "dispatch_kind": "threads", "grid": [4, 1, 1], "threads_per_threadgroup": [4, 1, 1],
        "buffers": [
            {"index": 0, "length": 16, "offset": 16, "alloc_length": 32, "buffer_id": "b_neg",
             "data_valid": True, "data": base64.b64encode(struct.pack("<4i", 1, 2, 3, 4)).decode(),
             "data_before": base64.b64encode(struct.pack("<4i", 10, 20, 30, 40)).decode()},
            {"index": 1, "length": 16, "offset": 0, "alloc_length": 16, "buffer_id": "b_out",
             "data_valid": True, "data": base64.b64encode(bytes(16)).decode()},
        ],
    }) + "\n", encoding="utf-8")
    r_neg = _run_cli("analyze", str(rec_neg), "--no-sem", "--json")
    assert r_neg.returncode == 0, f"Stage A with offset+data_before must not FP:\n{r_neg.stdout}\n{r_neg.stderr}"
    j_neg = json.loads(r_neg.stdout)
    assert j_neg["checks"]["stage_a"] == "passed" and j_neg["findings"] == [], j_neg

    # 2. Stale/unexact snapshot (data_valid: false) caps Stage A validation OOB to SUSPECT
    oob_src = (
        "#include <metal_stdlib>\nusing namespace metal;\n"
        "kernel void stale_oob(device int* out [[buffer(0)]], uint gid [[thread_position_in_grid]]) {\n"
        "  out[gid + 64] = int(gid);\n"
        "}\n"
    )
    rec_stale = tmp_path / "stage_a_stale.jsonl"
    rec_stale.write_text(json.dumps({
        "seq": 0, "pid": 1, "epoch": 0, "kernel": "stale_oob", "library_kind": "source",
        "source": oob_src, "dispatch_kind": "threads", "grid": [8, 1, 1], "threads_per_threadgroup": [8, 1, 1],
        "buffers": [
            {"index": 0, "length": 32, "offset": 0, "buffer_id": "b0",
             "data_valid": False, "data": base64.b64encode(bytes(32)).decode()},
        ],
    }) + "\n", encoding="utf-8")
    r_stale = _run_cli("analyze", str(rec_stale), "--no-sem", "--all", "--json")
    assert r_stale.returncode == 0, f"stale snapshot Stage A hit must cap to SUSPECT (exit 0):\n{r_stale.stdout}\n{r_stale.stderr}"
    j_stale = json.loads(r_stale.stdout)
    assert j_stale["findings"], f"expected SUSPECT gpu-validation finding:\n{j_stale}"
    assert all(f["tier"] == "suspect" for f in j_stale["findings"]), j_stale

    # 3. Pointer fixup rewritten to live replay gpuAddress replays cleanly on GPU
    ptr_src = (
        "#include <metal_stdlib>\nusing namespace metal;\n"
        "struct Holder { device int* ptr; };\n"
        "kernel void ptr_read(device const Holder* h [[buffer(0)]], device int* target [[buffer(1)]],\n"
        "                     device int* out [[buffer(2)]], uint gid [[thread_position_in_grid]]) {\n"
        "  out[gid] = h->ptr[gid] + target[0];\n"
        "}\n"
    )
    rec_ptr = tmp_path / "stage_a_ptr.jsonl"
    rec_ptr.write_text(json.dumps({
        "seq": 0, "pid": 1, "epoch": 0, "kernel": "ptr_read", "library_kind": "source",
        "source": ptr_src, "dispatch_kind": "threads", "grid": [4, 1, 1], "threads_per_threadgroup": [4, 1, 1],
        "buffers": [
            {"index": 0, "length": 16, "offset": 0, "buffer_id": "b_holder",
             "data_valid": True, "data": base64.b64encode(bytes(16)).decode()},
            {"index": 1, "length": 16, "offset": 0, "buffer_id": "b_target",
             "data_valid": True, "data": base64.b64encode(struct.pack("<4i", 5, 6, 7, 8)).decode()},
            {"index": 2, "length": 16, "offset": 0, "buffer_id": "b_out",
             "data_valid": True, "data": base64.b64encode(bytes(16)).decode()},
        ],
        "pointer_fixups": [
            {"in": "buffer", "index": 0, "offset": 0, "target": "b_target", "target_offset": 0},
        ],
    }) + "\n", encoding="utf-8")
    r_ptr = _run_cli("analyze", str(rec_ptr), "--no-sem", "--json")
    assert r_ptr.returncode == 0, f"Stage A pointer_fixups replay must succeed cleanly:\n{r_ptr.stdout}\n{r_ptr.stderr}"
    j_ptr = json.loads(r_ptr.stdout)
    assert j_ptr["checks"]["stage_a"] == "passed" and j_ptr["findings"] == [], j_ptr


def test_audit_guards_catch_forged_seal_fake_passed_stub_tautology_and_unwired_flag(tmp_path: Path) -> None:
    """Negative tests proving `scripts/audit.py`'s automated structural guards reject every
    trust-boundary, fake-passed, CLI-stub, tautology-theorem, and unwired-CLI-flag regression."""
    import importlib.util

    spec = importlib.util.spec_from_file_location("airlean_audit_mod", ROOT / "scripts" / "audit.py")
    assert spec and spec.loader
    audit_mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(audit_mod)

    # 1. Forged `airlean-check` seal in Pipeline.lean outside verifyStageBFindingsWithAirCheck
    t1 = tmp_path / "t_forged_seal"
    p_pipe = t1 / "lean" / "AIRLean" / "Native" / "Pipeline.lean"
    p_pipe.parent.mkdir(parents=True)
    p_pipe.write_text(
        'def parseEvalFindings : Unit := ()\n'
        'def gateAndSealFindings : Unit := let _ := { decider := "airlean-check" }; ()\n'
        'def wrongOwner : Unit := let _ := { decider := "verdictcheck" }; ()\n'
        'def verifyStageBFindingsWithAirCheck : Unit := ()\n',
        encoding="utf-8",
    )
    e1 = audit_mod._check_seal_provenance(t1)
    assert any("parseEvalFindings" in e for e in e1), e1
    assert any("gateAndSealFindings" in e for e in e1), e1
    assert any("replayStageBWitness" in e for e in e1), e1
    assert any('decider := "airlean-check"' in e for e in e1), e1
    assert any('decider := "verdictcheck"' in e and "wrongOwner" in e for e in e1), e1

    # 2. Raw `parseEvalFindings` call or unapproved `Seal.appendRecord` outside Pipeline.lean
    p_chk = t1 / "lean" / "Cmd" / "BadHandler.lean"
    p_chk.parent.mkdir(parents=True)
    p_chk.write_text(
        'def bad := parseEvalFindings\n'
        'def badSeal := AIRLean.Verdict.Seal.appendRecord x\n',
        encoding="utf-8",
    )
    e2 = audit_mod._check_seal_provenance(t1)
    assert any("BadHandler.lean" in e and "parseEvalFindings" in e for e in e2), e2
    assert any("BadHandler.lean" in e and "Seal.appendRecord" in e for e in e2), e2

    # 3. Direct fake `.passed` and `"not yet implemented"` CLI stub
    t2 = tmp_path / "t_status"
    p_nc = t2 / "lean" / "Cmd" / "NativeChecks.lean"
    p_nc.parent.mkdir(parents=True)
    p_nc.write_text(
        'def badStub : String := "not yet implemented"\n'
        'def badChecks := { stageA := .passed }\n'
        'def badQual := { stageB := CheckStatus.passed }\n',
        encoding="utf-8",
    )
    e3 = audit_mod._check_pipeline_status_integrity(t2)
    assert any("not yet implemented" in e for e in e3), e3
    assert any(".passed" in e and "badChecks" in e for e in e3), e3
    assert any("CheckStatus.passed" in e or ("badQual" in e and ".passed" in e) for e in e3), e3

    # 4. Tautology theorems (congrArg, subst; rfl, `: True`)
    t3 = tmp_path / "t_taut"
    p_taut = t3 / "lean" / "AIRLean" / "BadProofs.lean"
    p_taut.parent.mkdir(parents=True)
    p_taut.write_text(
        "theorem bad_congr (a b : Nat) (h : a = b) : Nat.succ a = Nat.succ b := congrArg Nat.succ h\n"
        "theorem bad_subst (a b : Nat) (h : a = b) : a = b := by subst h; rfl\n"
        "theorem bad_true : True := trivial\n",
        encoding="utf-8",
    )
    e4 = audit_mod._check_no_tautology_theorems(t3)
    assert any("bad_congr" in e for e in e4), e4
    assert any("bad_subst" in e for e in e4), e4
    assert any("bad_true" in e for e in e4), e4

    # 5. Unwired CLI flag in CliArgs.lean
    t4 = tmp_path / "t_cli"
    p_cli = t4 / "lean" / "AIRLean" / "Native" / "CliArgs.lean"
    p_cli.parent.mkdir(parents=True)
    p_cli.write_text('def f := "--bogus-unwired-flag"\n', encoding="utf-8")
    e5 = audit_mod._check_cli_flag_wiring(t4)
    assert any("--bogus-unwired-flag" in e for e in e5), e5

    # 6. Unapproved wildcard & named-variable error swallowing in Native/ or Cmd/
    t5 = tmp_path / "t_swallow"
    p_sw = t5 / "lean" / "Cmd" / "BadCatch.lean"
    p_sw.parent.mkdir(parents=True)
    p_sw.write_text(
        "def badWild : IO Unit := do\n  try pure () catch _ => pure ()\n"
        "def badUnit : IO Unit := do\n  try pure () catch e => pure ()\n"
        'def badStr : IO String := do\n  try pure "" catch err => pure ""\n'
        "def badNone : IO (Option Nat) := do\n  try pure none catch _e => pure none\n"
        "def badBool : IO Bool := do\n  try pure true catch e => pure false\n"
        "def badArr : IO (Array Nat) := do\n  try pure #[] catch e => pure #[]\n"
        "def badList : IO (List Nat) := do\n  try pure [] catch e => pure []\n"
        "def goodProp : IO (Except String Unit) := do\n"
        "  try pure (.ok ()) catch e => pure (.error (toString e))\n",
        encoding="utf-8",
    )
    e6 = audit_mod._check_no_swallowed_errors(t5)
    for fn in ("badWild", "badUnit", "badStr", "badNone", "badBool", "badArr", "badList"):
        assert any("BadCatch.lean" in e and fn in e for e in e6), (fn, e6)
    assert not any("goodProp" in e for e in e6), e6

    # 7. Test anti-cheating lint (assert True, except: pass/.../return/continue, skip, loose returncode)
    t6 = tmp_path / "t_tests"
    p_tst = t6 / "tests" / "test_fake.py"
    p_tst.parent.mkdir(parents=True)
    p_tst.write_text(
        "import pytest\n"
        "@pytest.mark.skip(reason='lazy')\n"
        "def test_cheating(r):\n"
        "    assert True\n"
        "    assert r.returncode in (0, 1, 3)\n"
        "    try:\n"
        "        pass\n"
        "    except Exception:\n"
        "        pass\n"
        "    try:\n"
        "        pass\n"
        "    except Exception:\n"
        "        ...\n"
        "    for _ in (1,):\n"
        "        try:\n"
        "            pass\n"
        "        except Exception:\n"
        "            continue\n"
        "    try:\n"
        "        pass\n"
        "    except Exception:\n"
        "        return\n",
        encoding="utf-8",
    )
    e7 = audit_mod._check_test_integrity(t6)
    assert any("assert True" in e for e in e7), e7
    assert any("loose `returncode in" in e for e in e7), e7
    assert any("except ...: pass" in e for e in e7), e7
    assert any("except ...: ..." in e for e in e7), e7
    assert any("except ...: continue" in e for e in e7), e7
    assert any("except ...: return" in e for e in e7), e7
    assert any("@pytest.mark.skip" in e for e in e7), e7

    # 8. Ratchet check catches silent deletion of theorems/tests/mutants
    t7 = tmp_path / "t_ratchet"
    (t7 / "lean").mkdir(parents=True)
    (t7 / "tests").mkdir(parents=True)
    (t7 / "lean" / "AxiomAudit.lean").write_text("#audit_axioms\n  AIRLean.OnlyOne\n", encoding="utf-8")
    (t7 / "lean" / "StatementsAudit.lean").write_text("#audit_statements\n  AIRLean.OnlyOne\n", encoding="utf-8")
    (t7 / "tests" / "test_airlean.py").write_text("def test_one(): pass\n", encoding="utf-8")
    e8 = audit_mod._check_ratchets(t7)
    assert any("AxiomAudit.lean" in e for e in e8), e8
    assert any("StatementsAudit.lean" in e for e in e8), e8
    assert any("test_airlean.py" in e for e in e8), e8


def test_self_mutation_seal_and_verdict_rejection(tmp_path: Path) -> None:
    """Runtime self-mutation negative check: `verdictcheck verify_seals` MUST reject missing seals,
    wrong-decider forged seals, and tier-downgraded seals; `airlean verify` MUST reject bogus certs."""
    strong_finding = {
        "tier": "definite", "kind": "oob-write", "kernel": "k_mut",
        "source": "sem", "line": 7, "rule": "out-of-bounds",
    }
    # 1. Empty seal log -> rejected
    empty_log = tmp_path / "empty_seals.jsonl"
    empty_log.write_text("", encoding="utf-8")
    r_empty = leanexe.ask_json(
        "verdictcheck", "verdictcheck",
        [{"op": "verify_seals", "seal_log": str(empty_log), "findings": [strong_finding]}],
    )[0]
    assert r_empty.get("ok") is False and len(r_empty.get("unsealed", [])) == 1, r_empty

    # 2. Forged decider (`fuzzcheck` claiming a `sem` finding) -> rejected
    forged_log = tmp_path / "forged_seals.jsonl"
    forged_log.write_text(
        json.dumps({"decider": "fuzzcheck", "source": "sem", "kind": "oob-write",
                    "tier": "definite", "kernel": "k_mut", "line": 7, "rule": "out-of-bounds"}) + "\n",
        encoding="utf-8",
    )
    r_forged = leanexe.ask_json(
        "verdictcheck", "verdictcheck",
        [{"op": "verify_seals", "seal_log": str(forged_log), "findings": [strong_finding]}],
    )[0]
    assert r_forged.get("ok") is False and len(r_forged.get("unsealed", [])) == 1, r_forged

    # 3. Tier-downgraded seal (`definite` seal trying to back `confirmed` finding) -> rejected
    conf_finding = {**strong_finding, "tier": "confirmed", "source": "gpu-validation"}
    tier_log = tmp_path / "tier_seals.jsonl"
    tier_log.write_text(
        json.dumps({"decider": "verdictcheck", "source": "gpu-validation", "kind": "oob-write",
                    "tier": "definite", "kernel": "k_mut"}) + "\n",
        encoding="utf-8",
    )
    r_tier = leanexe.ask_json(
        "verdictcheck", "verdictcheck",
        [{"op": "verify_seals", "seal_log": str(tier_log), "findings": [conf_finding]}],
    )[0]
    assert r_tier.get("ok") is False and len(r_tier.get("unsealed", [])) == 1, r_tier

    # 4. Bogus witness certificate passed to `airlean verify` -> non-zero exit & ok=False
    bad_cert = tmp_path / "bogus_cert.json"
    bad_cert.write_text(json.dumps({"schema": "airlean-witness", "schema_version": 2, "finding": strong_finding}), encoding="utf-8")
    rv = _run_cli("verify", str(bad_cert))
    assert rv.returncode == 3, f"expected cannot-check rc=3:\n{rv.stdout}\n{rv.stderr}"
    assert json.loads(rv.stdout.strip().splitlines()[-1]).get("ok") is False


@pytest.mark.toolchain
def test_property_randomized_metal_kernels_buggy_vs_fixed_with_real_seals(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    """Hypothesis property-based test: generates random `(buf_elems, oob_delta, access_kind)`
    Metal kernels and verifies every buggy kernel gets a sealed DEFINITE finding from independent
    `airlean-check` while every bounded fixed kernel stays clean (0 FP)."""
    from hypothesis import given, settings
    from hypothesis import strategies as st

    counter = {"n": 0}

    @settings(max_examples=6, deadline=None)
    @given(
        buf_elems=st.integers(min_value=16, max_value=32),
        oob_delta=st.integers(min_value=1, max_value=12),
        is_write=st.booleans(),
    )
    def _check_pair(buf_elems: int, oob_delta: int, is_write: bool) -> None:
        idx = counter["n"]
        counter["n"] += 1
        case_dir = tmp_path / f"prop_{idx}"
        case_dir.mkdir()
        k_bug = f"prop_bug_{idx}"
        k_ok = f"prop_ok_{idx}"
        if is_write:
            body_bug = f"out[gid + {oob_delta}] = int(gid);"
            body_ok = f"if (gid + {oob_delta} < {buf_elems}) out[gid + {oob_delta}] = int(gid);"
            want_kind = "oob-write"
        else:
            body_bug = f"out[gid] = inp[gid + {oob_delta}];"
            body_ok = f"if (gid + {oob_delta} < {buf_elems}) out[gid] = inp[gid + {oob_delta}];"
            want_kind = "oob-read"

        sig = (
            "(device int* out [[buffer(0)]], uint gid [[thread_position_in_grid]])"
            if is_write else
            "(device const int* inp [[buffer(0)]], device int* out [[buffer(1)]], uint gid [[thread_position_in_grid]])"
        )
        m_bug = case_dir / "bug.metal"
        m_ok = case_dir / "ok.metal"
        m_bug.write_text(f"#include <metal_stdlib>\nusing namespace metal;\nkernel void {k_bug}{sig} {{ {body_bug} }}\n", encoding="utf-8")
        m_ok.write_text(f"#include <metal_stdlib>\nusing namespace metal;\nkernel void {k_ok}{sig} {{ {body_ok} }}\n", encoding="utf-8")

        buf_sz_arg = f"{buf_elems * 4}" if is_write else f"{buf_elems * 4},{buf_elems * 4}"
        seal_log = case_dir / "seals.jsonl"
        monkeypatch.setenv("AIRLEAN_SEAL_LOG", str(seal_log))
        rb = _run_cli(
            "kernel", str(m_bug), "--kernel", k_bug,
            "--grid", str(buf_elems), "--threadgroup", str(buf_elems),
            "--buffer-sizes", buf_sz_arg,
            "--no-gpu", "--json",
        )
        assert rb.returncode == 1, f"buggy kernel (n={buf_elems}, d={oob_delta}, w={is_write}) missed:\n{rb.stdout}\n{rb.stderr}"
        jb = json.loads(rb.stdout.strip().splitlines()[-1])
        assert any(f["kind"] == want_kind and f["tier"] == "definite" for f in jb["findings"]), jb
        seals = [json.loads(ln) for ln in seal_log.read_text(encoding="utf-8").splitlines() if ln.strip()]
        assert any(s.get("decider") == "airlean-check" and s.get("kind") == want_kind for s in seals), seals

        ro = _run_cli(
            "kernel", str(m_ok), "--kernel", k_ok,
            "--grid", str(buf_elems), "--threadgroup", str(buf_elems),
            "--buffer-sizes", buf_sz_arg,
            "--no-gpu", "--json",
        )
        assert ro.returncode == 0, f"fixed kernel (n={buf_elems}, d={oob_delta}, w={is_write}) false-positived:\n{ro.stdout}\n{ro.stderr}"
        assert json.loads(ro.stdout.strip().splitlines()[-1])["findings"] == []

    _check_pair()


@pytest.mark.gpu
@pytest.mark.toolchain
def test_property_gpu_randomized_stage_a_b_d_agreement(tmp_path: Path) -> None:
    """Hypothesis GPU property test: randomized safe Metal kernels pass Stage A, Stage B, and
    Stage D (`--diffexec`) with zero findings."""
    from hypothesis import given, settings
    from hypothesis import strategies as st

    counter = {"n": 0}

    @settings(max_examples=3, deadline=None)
    @given(
        n=st.integers(min_value=4, max_value=16),
        c=st.integers(min_value=1, max_value=50),
    )
    def _check_gpu(n: int, c: int) -> None:
        idx = counter["n"]
        counter["n"] += 1
        d = tmp_path / f"gpu_prop_{idx}"
        d.mkdir()
        ok_m = d / "ok.metal"
        ok_m.write_text(
            "#include <metal_stdlib>\nusing namespace metal;\n"
            f"kernel void g_ok_{idx}(device int* out [[buffer(0)]], uint gid [[thread_position_in_grid]]) {{\n"
            f"  if (gid < {n}) out[gid] = int(gid) * 3 + {c};\n}}\n",
            encoding="utf-8",
        )
        r_ok = _run_cli(
            "kernel", str(ok_m), "--grid", str(n), "--threadgroup", str(n),
            "--buffer-sizes", str(n * 4), "--diffexec", "--json",
        )
        assert r_ok.returncode == 0, f"{r_ok.stdout}\n{r_ok.stderr}"
        j_ok = json.loads(r_ok.stdout.strip().splitlines()[-1])
        assert j_ok["checks"]["stage_a"] == "passed"
        assert j_ok["checks"]["stage_b"] == "passed"
        assert j_ok["checks"]["stage_d"] == "passed"
        assert j_ok["findings"] == []

    _check_gpu()


@pytest.mark.toolchain
def test_honest_inter_dispatch_require_coverage_kernel_seal_and_fuzz_unsupported(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    """End-to-end regressions for fixed logical/wiring defects:
    1. `inter_dispatch` reports `not_run` without `.events.jsonl`, `passed` for a 1-op trace, and
       `incomplete` for a multi-op trace whose pair ordering did not run.
    2. `--require-coverage 100%` is wired into `analyze` and exits 3 when coverage is 0/1.
    3. `airlean kernel` verifies Stage B safety bugs via independent `airlean-check` (logs real seal).
    4. `fuzz --target torch --ops bogus_op` marks unknown ops unsupported and exits 3 (never fake `clean`)."""
    import base64

    ok_src = (
        "#include <metal_stdlib>\nusing namespace metal;\n"
        "kernel void k_ok(device int* out [[buffer(0)]], uint gid [[thread_position_in_grid]]) {\n"
        "  out[gid] = int(gid);\n"
        "}\n"
    )
    oob_src = (
        "#include <metal_stdlib>\nusing namespace metal;\n"
        "kernel void k_ok(device int* out [[buffer(0)]], uint gid [[thread_position_in_grid]]) {\n"
        "  out[gid + 64] = int(gid);\n"
        "}\n"
    )
    rec = tmp_path / "rec.jsonl"
    rec.write_text(
        json.dumps({
            "seq": 0, "pid": 1, "epoch": 0, "kernel": "k_ok", "source": ok_src,
            "dispatch_kind": "threads", "grid": [4, 1, 1], "threads_per_threadgroup": [4, 1, 1],
            "threadgroups_per_grid": [1, 1, 1],
            "buffers": [{"index": 0, "length": 16, "offset": 0, "data_valid": True,
                         "data": base64.b64encode(bytes(16)).decode()}],
        }) + "\n",
        encoding="utf-8",
    )

    # 1a. No `.events.jsonl` -> inter_dispatch MUST be `not_run`, never `passed`
    r_no_ev = _run_cli("analyze", str(rec), "--no-gpu", "--json")
    assert r_no_ev.returncode == 0, f"{r_no_ev.stdout}\n{r_no_ev.stderr}"
    j_no_ev = json.loads(r_no_ev.stdout)
    assert j_no_ev["checks"]["inter_dispatch"] == "not_run", j_no_ev

    # 1b. Single-op `.events.jsonl` -> zero inter-dispatch pairs -> `passed`
    ev_path = Path(str(rec) + ".events.jsonl")
    ev_path.write_text(
        json.dumps({"ev": "dispatch", "n": 0, "cb": 1, "enc": 1, "seq": 0, "kernel": "k_ok"}) + "\n",
        encoding="utf-8",
    )
    r_1op = _run_cli("analyze", str(rec), "--no-gpu", "--json")
    assert r_1op.returncode == 0, f"{r_1op.stdout}\n{r_1op.stderr}"
    assert json.loads(r_1op.stdout)["checks"]["inter_dispatch"] == "passed"

    # 1c. Two-op `.events.jsonl` -> multi-op ordering not run -> `incomplete` (never fake `passed`)
    ev_path.write_text(
        json.dumps({"ev": "dispatch", "n": 0, "cb": 1, "enc": 1, "seq": 0, "kernel": "k_ok"}) + "\n"
        + json.dumps({"ev": "dispatch", "n": 1, "cb": 1, "enc": 1, "seq": 1, "kernel": "k_ok"}) + "\n",
        encoding="utf-8",
    )
    r_2op = _run_cli("analyze", str(rec), "--no-gpu", "--json")
    assert r_2op.returncode == 0, f"{r_2op.stdout}\n{r_2op.stderr}"
    assert json.loads(r_2op.stdout)["checks"]["inter_dispatch"] == "incomplete"

    # 2. `--require-coverage 100%` exits 3 (`untrusted`) when Stage B is skipped (0/1 full)
    r_cov = _run_cli("analyze", str(rec), "--no-gpu", "--no-sem", "--no-hazard", "--require-coverage", "100%", "--json")
    assert r_cov.returncode == 3, f"expected exit 3 on coverage shortfall:\n{r_cov.stdout}\n{r_cov.stderr}"
    j_cov = json.loads(r_cov.stdout)
    assert any("below required 100/100" in u for u in j_cov["untrusted"]), j_cov

    # 3. `airlean kernel` runs real `airlean-check` witness replay and logs `airlean-check` seal
    oob_m = tmp_path / "oob.metal"
    oob_m.write_text(oob_src, encoding="utf-8")
    seal_log = tmp_path / "kernel_seals.jsonl"
    monkeypatch.setenv("AIRLEAN_SEAL_LOG", str(seal_log))
    r_kn = _run_cli(
        "kernel", str(oob_m), "--kernel", "k_ok", "--grid", "4,1,1", "--threadgroup", "4,1,1",
        "--buffer-sizes", "64", "--no-gpu", "--json",
    )
    assert r_kn.returncode == 1, f"expected kernel OOB rc=1:\n{r_kn.stdout}\n{r_kn.stderr}"
    seals = [json.loads(ln) for ln in seal_log.read_text(encoding="utf-8").splitlines() if ln.strip()]
    assert any(s.get("decider") == "airlean-check" and s.get("kind") == "oob-write" for s in seals), seals

    # 4. Real `frameworkProbePy` in `fuzz --target torch --ops bogus_op` emits `unsupported`, never fake `clean`
    fake_site = tmp_path / "fake_site"
    (fake_site / "torch").mkdir(parents=True)
    (fake_site / "torch" / "__init__.py").write_text(
        "class _Mps:\n    @staticmethod\n    def is_available(): return True\n"
        "class backends:\n    mps = _Mps()\n"
        "float32 = float16 = bfloat16 = int32 = 'dt'\n",
        encoding="utf-8",
    )
    monkeypatch.setenv("PYTHONPATH", str(fake_site))
    r_fz = _run_cli(
        "fuzz", "--target", "torch", "--ops", "bogus_op", "--trials", "1",
        "--python", sys.executable, "--json",
    )
    assert r_fz.returncode == 3, f"expected exit 3 when ops_checked==0:\n{r_fz.stdout}\n{r_fz.stderr}"
    j_fz = json.loads(r_fz.stdout)
    assert j_fz["ok"] is False and j_fz["ops_checked"] == 0, j_fz
    assert any("unsupported op skipped" in n for n in j_fz["notes"]), j_fz
    assert any("no fuzz ops checked" in u for u in j_fz["untrusted"]), j_fz


# --- v2.0.0 E2E regressions ---


@pytest.mark.toolchain
def test_v2_findings_v1_diff_merge_and_report(tmp_path: Path) -> None:
    """`analyze --shard 1/2` + `2/2` emit `schema_version == 1`; `diff`, `merge`, and `report --format sarif`
    work end-to-end and keep suppressed findings suppressed in SARIF & diff."""
    import base64

    oob_src = (
        "#include <metal_stdlib>\nusing namespace metal;\n"
        "kernel void sh_oob_a(device int* out [[buffer(0)]], uint gid [[thread_position_in_grid]]) {\n"
        "  out[gid + 64] = int(gid);\n"
        "}\n"
        "kernel void sh_oob_b(device int* out [[buffer(0)]], uint gid [[thread_position_in_grid]]) {\n"
        "  out[gid + 64] = int(gid);\n"
        "}\n"
    )
    z16 = base64.b64encode(bytes(16)).decode("ascii")
    rec = tmp_path / "sharded.jsonl"
    rec.write_text(
        json.dumps({
            "seq": 1, "pid": 1, "epoch": 0, "kernel": "sh_oob_a", "source": oob_src,
            "dispatch_kind": "threads", "grid": [4, 1, 1], "threads_per_threadgroup": [4, 1, 1],
            "threadgroups_per_grid": [1, 1, 1],
            "buffers": [{"index": 0, "length": 16, "offset": 0, "data_valid": True, "data": z16}],
        }) + "\n"
        + json.dumps({
            "seq": 2, "pid": 1, "epoch": 0, "kernel": "sh_oob_b", "source": oob_src,
            "dispatch_kind": "threads", "grid": [4, 1, 1], "threads_per_threadgroup": [4, 1, 1],
            "threadgroups_per_grid": [1, 1, 1],
            "buffers": [{"index": 0, "length": 16, "offset": 0, "data_valid": True, "data": z16}],
        }) + "\n",
        encoding="utf-8",
    )

    s1_path = tmp_path / "shard1.json"
    s2_path = tmp_path / "shard2.json"
    r1 = _run_cli("analyze", str(rec), "--shard", "1/2", "--no-gpu", "--no-hazard", "--json")
    assert r1.returncode == 1, f"{r1.stdout}\n{r1.stderr}"
    j1 = json.loads(r1.stdout)
    assert j1["schema"] == "airlean-findings" and j1["schema_version"] == 1, j1
    assert len(j1["findings"]) >= 1, j1
    s1_path.write_text(json.dumps(j1), encoding="utf-8")

    r2 = _run_cli("analyze", str(rec), "--shard", "2/2", "--no-gpu", "--no-hazard", "--json")
    assert r2.returncode == 1, f"{r2.stdout}\n{r2.stderr}"
    j2 = json.loads(r2.stdout)
    assert j2["schema"] == "airlean-findings" and j2["schema_version"] == 1, j2
    assert len(j2["findings"]) >= 1, j2
    s2_path.write_text(json.dumps(j2), encoding="utf-8")

    # diff shard1 vs shard2
    rd = _run_cli("diff", str(s1_path), str(s2_path), "--json")
    assert rd.returncode == 1, f"expected exit 1 for new definite finding in shard2:\n{rd.stdout}\n{rd.stderr}"
    jd = json.loads(rd.stdout)
    assert len(jd["added"]) >= 1 and jd["exit_code"] == 1, jd

    # merge shard1 + shard2
    merged_path = tmp_path / "merged.json"
    rm = _run_cli("merge", str(s1_path), str(s2_path), "-o", str(merged_path))
    assert rm.returncode == 1, f"{rm.stdout}\n{rm.stderr}"
    jm = json.loads(merged_path.read_text(encoding="utf-8"))
    assert jm["schema_version"] == 1 and len(jm["findings"]) >= 2, jm

    # report --format sarif on merged findings
    sarif_path = tmp_path / "merged.sarif"
    rr = _run_cli("report", str(merged_path), "--format", f"sarif:{sarif_path}")
    assert rr.returncode == 0, f"{rr.stdout}\n{rr.stderr}"
    sarif = json.loads(sarif_path.read_text(encoding="utf-8"))
    assert sarif["version"] == "2.1.0" and len(sarif["runs"][0]["results"]) == len(jm["findings"]), sarif

    # Suppress finding using canonical `details.suppressed` field (matching PipelineFinding.toJson)
    sup_doc = json.loads(json.dumps(j2))
    for f in sup_doc["findings"]:
        f.setdefault("details", {})["suppressed"] = "waived-for-test"
        f["suppressed"] = "waived-for-test"
        f["suppressed_bool"] = True
    sup_path = tmp_path / "shard2_sup.json"
    sup_path.write_text(json.dumps(sup_doc), encoding="utf-8")

    rd_sup = _run_cli("diff", str(s1_path), str(sup_path), "--json")
    assert rd_sup.returncode == 0, f"suppressed finding must not fail diff:\n{rd_sup.stdout}\n{rd_sup.stderr}"
    jd_sup = json.loads(rd_sup.stdout)
    assert jd_sup["added"] == [], jd_sup

    sarif_sup_path = tmp_path / "sup.sarif"
    rr_sup = _run_cli("report", str(sup_path), "--format", f"sarif:{sarif_sup_path}")
    assert rr_sup.returncode == 0, f"{rr_sup.stdout}\n{rr_sup.stderr}"
    sarif_sup = json.loads(sarif_sup_path.read_text(encoding="utf-8"))
    results_sup = sarif_sup["runs"][0]["results"]
    assert results_sup and all(r.get("suppressions") for r in results_sup), sarif_sup


def test_v2_security_rec_unpack_rejects_symlink_and_cli_fail_closed(tmp_path: Path) -> None:
    """Security & fail-closed CLI regressions:
    - `rec unpack` rejects a `.tar.gz` containing a symlink (`evil -> /etc/hosts`) without extracting it.
    - `clean --older-than 1 --yes` exits 2 (unknown/removed option rejected, zero data loss).
    - `export <rec> --seq 999` exits 2 (never silently exports dispatch 0).
    - `verify <valid_cert> <tampered_cert>` exits non-zero (must check the 2nd cert).
    - `perf <rec_without_perf_sidecar>` exits 2 (never fabricates 0 ns)."""
    import io
    import tarfile

    # 1. Symlink inside tar.gz rejected by rec unpack
    evil_tar = tmp_path / "evil.tar.gz"
    with tarfile.open(evil_tar, "w:gz") as tf:
        sym = tarfile.TarInfo("evil")
        sym.type = tarfile.SYMTYPE
        sym.linkname = "/etc/hosts"
        tf.addfile(sym)
        payload = b"{}\n"
        reg = tarfile.TarInfo("ok.jsonl")
        reg.size = len(payload)
        tf.addfile(reg, io.BytesIO(payload))
    unpack_out = tmp_path / "evil_unpacked"
    ru = _run_cli("rec", "unpack", str(evil_tar), "--out", str(unpack_out))
    assert ru.returncode == 2, f"rec unpack must reject symlink archive with exit 2:\n{ru.stdout}\n{ru.stderr}"
    assert not (unpack_out / "evil").exists() and not (unpack_out / "evil").is_symlink()
    assert not (unpack_out / "ok.jsonl").exists()

    # 2. clean --older-than 1 --yes exits 2 (rejected, zero data loss)
    rc = _run_cli("clean", "--older-than", "1", "--yes")
    assert rc.returncode == 2, f"expected exit 2 for removed --older-than:\n{rc.stdout}\n{rc.stderr}"

    # 3. export --seq 999 exits 2 (never silently exports dispatch 0)
    rec = tmp_path / "one.jsonl"
    rec.write_text(json.dumps({
        "seq": 0, "pid": 1, "epoch": 0, "kernel": "k0",
        "source": "kernel void k0() {}", "dispatch_kind": "threads",
        "grid": [1, 1, 1], "threads_per_threadgroup": [1, 1, 1],
        "threadgroups_per_grid": [1, 1, 1], "buffers": [],
    }) + "\n", encoding="utf-8")
    exp_out = tmp_path / "exp_999"
    re_ = _run_cli("export", str(rec), "--seq", "999", "--out", str(exp_out))
    assert re_.returncode == 2, f"expected exit 2 for missing --seq 999:\n{re_.stdout}\n{re_.stderr}"
    assert not exp_out.exists()

    # 4. verify <cert1> <cert2> checks both certs and exits non-zero on tampered 2nd cert
    cert1 = tmp_path / "cert1.json"
    cert2 = tmp_path / "cert2.json"
    cert1.write_text(json.dumps({
        "schema": "airlean-witness", "schema_version": 2,
        "finding": {"tier": "definite", "kind": "oob-write", "kernel": "k0", "source": "sem", "line": 1},
    }), encoding="utf-8")
    cert2.write_text(json.dumps({
        "schema": "airlean-witness", "schema_version": 2,
        "finding": {"tier": "definite", "kind": "oob-write", "kernel": "k0", "source": "sem", "line": 999},
    }), encoding="utf-8")
    rv = _run_cli("verify", str(cert1), str(cert2))
    assert rv.returncode == 3, f"expected exit 3 on tampered 2nd cert:\n{rv.stdout}\n{rv.stderr}"
    jv = json.loads(rv.stdout.strip().splitlines()[-1])
    assert jv.get("ok") is False, jv
    assert len(jv["results"]) == 2, jv

    # 5. perf without .perf.jsonl sidecar exits 2 (never fabricates 0 ns)
    rp = _run_cli("perf", str(rec), "--json")
    assert rp.returncode == 2, f"expected exit 2 without .perf.jsonl sidecar:\n{rp.stdout}\n{rp.stderr}"
    jp = json.loads(rp.stdout.strip().splitlines()[-1])
    assert jp.get("ok") is False and "missing perf sidecar" in jp.get("error", ""), jp


@pytest.mark.toolchain
def test_v2_untrusted_allow_empty_and_symbolic_stage_c(tmp_path: Path) -> None:
    """Empty recordings fail closed (exit 3) without `--allow-empty`, `--untrusted` skips Stage A
    (`not_requested`), and `airlean kernel --symbolic` runs Stage C cleanly without crashing on missing `launch.json`."""
    import base64

    empty_rec = tmp_path / "empty.jsonl"
    empty_rec.write_text("", encoding="utf-8")
    r_no_allow = _run_cli("analyze", str(empty_rec), "--no-gpu", "--no-hazard", "--json")
    assert r_no_allow.returncode == 3, f"expected exit 3 on empty recording:\n{r_no_allow.stdout}\n{r_no_allow.stderr}"
    assert json.loads(r_no_allow.stdout)["untrusted"] == ["no launches analysed"]

    r_allow = _run_cli("analyze", str(empty_rec), "--allow-empty", "--no-gpu", "--no-hazard", "--json")
    assert r_allow.returncode == 0, f"expected exit 0 with --allow-empty:\n{r_allow.stdout}\n{r_allow.stderr}"

    ok_src = (
        "#include <metal_stdlib>\nusing namespace metal;\n"
        "kernel void k_ok(device int* out [[buffer(0)]], uint gid [[thread_position_in_grid]]) {\n"
        "  out[gid] = int(gid);\n"
        "}\n"
    )
    rec = tmp_path / "ok.jsonl"
    rec.write_text(json.dumps({
        "seq": 1, "pid": 1, "epoch": 0, "kernel": "k_ok", "source": ok_src,
        "dispatch_kind": "threads", "grid": [4, 1, 1], "threads_per_threadgroup": [4, 1, 1],
        "threadgroups_per_grid": [1, 1, 1],
        "buffers": [{"index": 0, "length": 16, "offset": 0, "data_valid": True,
                     "data": base64.b64encode(bytes(16)).decode("ascii")}],
    }) + "\n", encoding="utf-8")
    r_untr = _run_cli("analyze", str(rec), "--untrusted", "--no-hazard", "--json")
    assert r_untr.returncode == 0, f"{r_untr.stdout}\n{r_untr.stderr}"
    j_untr = json.loads(r_untr.stdout)
    assert j_untr["checks"]["stage_a"] == "not_requested", j_untr

    ok_metal = tmp_path / "ok.metal"
    ok_metal.write_text(ok_src, encoding="utf-8")
    r_sym = _run_cli(
        "kernel", str(ok_metal), "--kernel", "k_ok",
        "--grid", "4,1,1", "--threadgroup", "4,1,1",
        "--no-gpu", "--symbolic", "--json",
    )
    assert r_sym.returncode == 0, f"kernel --symbolic failed:\n{r_sym.stdout}\n{r_sym.stderr}"
    j_sym = json.loads(r_sym.stdout.strip().splitlines()[-1])
    assert j_sym["checks"]["stage_c"] == "passed", j_sym
    assert not any("launch.json" in tf for tf in j_sym.get("tool_failures", [])), j_sym


def test_v2_fuzz_confirmed_survives_guards_and_logs_seal(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    """Confirmed framework fuzz discrepancy (`grad_hardtanh`: gpu=1.0, ref=0.0 at x=1.0, lo=-1.0, hi=1.0)
    survives Verdict.Guards, exits 1 with `tier == "confirmed"`, and records a `decider == "fuzzcheck"` seal."""
    fake_site = tmp_path / "fake_torch_site"
    torch_dir = fake_site / "torch"
    torch_dir.mkdir(parents=True)
    (torch_dir / "__init__.py").write_text(
        "class _Mps:\n"
        "    @staticmethod\n"
        "    def is_available(): return True\n"
        "class backends:\n"
        "    mps = _Mps()\n"
        "float32 = float16 = bfloat16 = int32 = 'float32'\n"
        "uint8 = 'uint8'\n"
        "class _Scalar:\n"
        "    def __init__(self, v): self._v = v\n"
        "    def item(self): return self._v\n"
        "class _Tensor:\n"
        "    def __init__(self, data, dev='cpu', requires_grad=False):\n"
        "        self.data = [float(x) for x in data]\n"
        "        self.dev = dev\n"
        "        self.requires_grad = requires_grad\n"
        "        self.grad = None\n"
        "    def __getitem__(self, i): return _Scalar(self.data[i])\n"
        "    def detach(self): return self\n"
        "    def contiguous(self): return self\n"
        "    def view(self, _dt): return self\n"
        "    def cpu(self): return _Tensor(self.data, 'cpu')\n"
        "    def equal(self, other): return self.data == other.data\n"
        "    def sum(self): return _Loss(self)\n"
        "class _Loss:\n"
        "    def __init__(self, x): self._x = x\n"
        "    def backward(self):\n"
        "        x = self._x\n"
        "        if x.dev == 'mps':\n"
        "            x.grad = _Tensor([1.0 if v == 1.0 else (1.0 if -1.0 < v < 1.0 else 0.0) for v in x.data], 'mps')\n"
        "        else:\n"
        "            x.grad = _Tensor([1.0 if -1.0 < v < 1.0 else 0.0 for v in x.data], 'cpu')\n"
        "def tensor(xs, dtype=None, device='cpu', requires_grad=False):\n"
        "    return _Tensor(xs, dev=str(device), requires_grad=requires_grad)\n"
        "class _F:\n"
        "    @staticmethod\n"
        "    def hardtanh(x, lo, hi): return x\n"
        "class nn:\n"
        "    functional = _F()\n",
        encoding="utf-8",
    )
    seal_log = tmp_path / "fuzz_seals.jsonl"
    monkeypatch.setenv("PYTHONPATH", str(fake_site))
    monkeypatch.setenv("AIRLEAN_SEAL_LOG", str(seal_log))
    r = _run_cli(
        "fuzz", "--target", "torch", "--ops", "grad_hardtanh",
        "--trials", "1", "--python", sys.executable,
        "--target-profile", "apple-m4-pro-macos-27.2-26b123", "--json",
    )
    assert r.returncode == 1, f"expected exit 1 for confirmed grad_hardtanh bug:\n{r.stdout}\n{r.stderr}"
    j = json.loads(r.stdout)
    assert any(f.get("tier") == "confirmed" for f in j["findings"]), j
    seals = [json.loads(ln) for ln in seal_log.read_text(encoding="utf-8").splitlines() if ln.strip()]
    assert any(s.get("decider") == "fuzzcheck" and s.get("tier") == "confirmed" for s in seals), seals


@pytest.mark.toolchain
def test_v2_lint_isolation_and_threadgroups_dispatch(tmp_path: Path) -> None:
    """1. Static float-CAS lint isolates findings to the target kernel (never blames `k_clean` for `k_cas`).
    2. `airlean kernel --dispatch-kind threadgroups --grid 2,1,1 --threadgroup 4,1,1` catches OOB at `gid >= 4`
       when buffer size is 16 bytes (4 ints), proving Stage B honors `dispatchKind == "threadgroups"`."""
    two_k = tmp_path / "two_kernels.ll"
    two_k.write_text(
        'target datalayout = "e-p:64:64:64-i32:32:32-f32:32:32"\n'
        "define void @k_clean(float addrspace(1)* %out) {\n"
        "entry:\n"
        "  store float 1.0, float addrspace(1)* %out, align 4\n"
        "  ret void\n"
        "}\n"
        "define void @k_cas(float addrspace(1)* %out) {\n"
        "entry:\n"
        "  %exp = alloca float, align 4\n"
        "  store float 0.0, float* %exp, align 4\n"
        "  %old = call float @air.atomic.global.cmpxchg.weak.f32(float addrspace(1)* %out, float* %exp, float 1.0)\n"
        "  %cmp = fcmp oeq float %old, 0.0\n"
        "  br i1 %cmp, label %done, label %done\n"
        "done:\n"
        "  ret void\n"
        "}\n"
        "!air.kernel = !{!0, !4}\n"
        "!0 = !{void (float addrspace(1)*)* @k_clean, !1, !2}\n"
        "!1 = !{}\n"
        "!2 = !{!3}\n"
        '!3 = !{i32 0, !"air.buffer", !"air.location_index", i32 0, i32 1, !"air.read_write", !"air.address_space", i32 1, !"air.arg_type_size", i32 4, !"air.arg_type_align_size", i32 4, !"air.arg_type_name", !"float", !"air.arg_name", !"out"}\n'
        "!4 = !{void (float addrspace(1)*)* @k_cas, !1, !5}\n"
        "!5 = !{!3}\n",
        encoding="utf-8",
    )
    rk = _run_cli("kernel", str(two_k), "--kernel", "k_clean", "--grid", "1", "--threadgroup", "1", "--no-gpu", "--json")
    assert rk.returncode == 0, f"k_clean must not be blamed for k_cas lint:\n{rk.stdout}\n{rk.stderr}"
    jk = json.loads(rk.stdout.strip().splitlines()[-1])
    assert jk["findings"] == [], jk

    # Default synthetic buffer in `airlean kernel` is max(64, gx*gy*gz*4) = 64 bytes (16 ints).
    # Writing out[gid + 12] stays in-bounds under `--dispatch-kind threads` (gid 0..1 -> idx 12..13)
    # and overflows past 64 bytes under `--dispatch-kind threadgroups` (gid 0..7 -> idx 12..19).
    tg_metal = tmp_path / "tg_oob.metal"
    tg_src = (
        "#include <metal_stdlib>\nusing namespace metal;\n"
        "kernel void tg_oob(device int* out [[buffer(0)]], uint gid [[thread_position_in_grid]]) {\n"
        "  out[gid + 12] = int(gid);\n"
        "}\n"
    )
    tg_metal.write_text(tg_src, encoding="utf-8")
    rt_threads = _run_cli(
        "kernel", str(tg_metal), "--kernel", "tg_oob",
        "--dispatch-kind", "threads", "--grid", "2,1,1", "--threadgroup", "4,1,1",
        "--buffer-sizes", "64", "--no-gpu", "--json",
    )
    assert rt_threads.returncode == 0, f"expected clean under dispatch-kind=threads:\n{rt_threads.stdout}\n{rt_threads.stderr}"
    rt = _run_cli(
        "kernel", str(tg_metal), "--kernel", "tg_oob",
        "--dispatch-kind", "threadgroups", "--grid", "2,1,1", "--threadgroup", "4,1,1",
        "--buffer-sizes", "64", "--no-gpu", "--json",
    )
    assert rt.returncode == 1, f"expected OOB at gid>=4 for 2 threadgroups x 4 threads:\n{rt.stdout}\n{rt.stderr}"
    jt = json.loads(rt.stdout.strip().splitlines()[-1])
    assert any(f.get("kind") == "oob-write" and f.get("tier") == "definite" for f in jt["findings"]), jt

    # Also verify explicit 16-byte buffer in `airlean analyze` with dispatch_kind="threadgroups" catches out[gid] OOB.
    import base64

    tg_rec_src = (
        "#include <metal_stdlib>\nusing namespace metal;\n"
        "kernel void tg_oob16(device int* out [[buffer(0)]], uint gid [[thread_position_in_grid]]) {\n"
        "  out[gid] = int(gid);\n"
        "}\n"
    )
    tg_rec = tmp_path / "tg_oob16.jsonl"
    tg_rec.write_text(json.dumps({
        "seq": 1, "pid": 1, "epoch": 0, "kernel": "tg_oob16", "source": tg_rec_src,
        "dispatch_kind": "threadgroups", "grid": [2, 1, 1], "threads_per_threadgroup": [4, 1, 1],
        "threadgroups_per_grid": [2, 1, 1],
        "buffers": [{"index": 0, "length": 16, "offset": 0, "data_valid": True,
                     "data": base64.b64encode(bytes(16)).decode("ascii")}],
    }) + "\n", encoding="utf-8")
    ra = _run_cli("analyze", str(tg_rec), "--no-gpu", "--no-hazard", "--json")
    assert ra.returncode == 1, f"expected OOB at gid>=4 for 16-byte buffer:\n{ra.stdout}\n{ra.stderr}"
    ja = json.loads(ra.stdout)
    assert any(f.get("kind") == "oob-write" and f.get("tier") == "definite" for f in ja["findings"]), ja


# --- Round-2 adversarial E2E regressions ---


@pytest.mark.toolchain
def test_r2_security_matrix_stds_traversal_rotate_archive_and_strict_fail_on(tmp_path: Path) -> None:
    """Round-2 security & strict CLI validation regressions:
    - `kernel --msl-matrix --matrix-stds ../../tmp/...` fails closed without writing outside workDir.
    - `report-fp --archive` (bare flag) writes `<out>.tar.gz`.
    - `merge --fail-on confimed` and `diff --fail-on confimed` exit 2.
    - `rec unpack -` and `rec pack --out -` fail closed (exit 2, no stdin hang)."""
    ok_metal = tmp_path / "ok.metal"
    ok_metal.write_text(
        "#include <metal_stdlib>\nusing namespace metal;\n"
        "kernel void ok_k(device int* out [[buffer(0)]], uint gid [[thread_position_in_grid]]) {\n"
        "  out[gid] = int(gid);\n"
        "}\n",
        encoding="utf-8",
    )
    evil_target = Path("/tmp/airlean_r2_evil_matrix.ll")
    if evil_target.exists():
        evil_target.unlink()
    r_mat = _run_cli(
        "kernel", str(ok_metal), "--msl-matrix", "--matrix-stds", "../../tmp/airlean_r2_evil_matrix",
        "--no-gpu", "--json",
    )
    assert r_mat.returncode == 2, f"expected exit 2 for traversal --matrix-stds:\n{r_mat.stdout}\n{r_mat.stderr}"
    assert not evil_target.exists(), f"traversal wrote {evil_target}"

    rec = tmp_path / "fp.jsonl"
    rec.write_text(json.dumps({
        "seq": 1, "pid": 1, "epoch": 0, "kernel": "ok_k",
        "source": ok_metal.read_text(encoding="utf-8"),
        "dispatch_kind": "threads", "grid": [4, 1, 1], "threads_per_threadgroup": [4, 1, 1],
        "threadgroups_per_grid": [1, 1, 1], "buffers": [],
    }) + "\n", encoding="utf-8")
    fp_dir = tmp_path / "fp_out"
    r_fp = _run_cli("report-fp", str(rec), "--out", str(fp_dir), "--archive")
    assert r_fp.returncode == 0, f"bare --archive failed:\n{r_fp.stdout}\n{r_fp.stderr}"
    assert Path(f"{fp_dir}.tar.gz").is_file(), f"expected {fp_dir}.tar.gz to be created"

    doc = {"schema": "airlean-findings", "schema_version": 1, "findings": [], "coverage": {"launches": 1, "full": 1}}
    doc_a = tmp_path / "a.json"
    doc_b = tmp_path / "b.json"
    doc_a.write_text(json.dumps(doc), encoding="utf-8")
    doc_b.write_text(json.dumps(doc), encoding="utf-8")
    r_merge = _run_cli("merge", str(doc_a), "--fail-on", "confimed")
    assert r_merge.returncode == 2, f"expected exit 2 for typo --fail-on in merge:\n{r_merge.stdout}\n{r_merge.stderr}"
    r_diff = _run_cli("diff", str(doc_a), str(doc_b), "--fail-on", "confimed")
    assert r_diff.returncode == 2, f"expected exit 2 for typo --fail-on in diff:\n{r_diff.stdout}\n{r_diff.stderr}"

    bin_path = leanexe.require(leanexe.PROD_BIN, "rec stdin/stdout rejection")
    r_unp = subprocess.run(
        [str(bin_path), "cli", "rec", "unpack", "-", "--out", str(tmp_path / "unp")],
        capture_output=True, text=True, timeout=15, stdin=subprocess.DEVNULL,
    )
    assert r_unp.returncode == 2, f"expected exit 2 for rec unpack -:\n{r_unp.stdout}\n{r_unp.stderr}"
    r_pk = _run_cli("rec", "pack", str(rec), "--out", "-")
    assert r_pk.returncode == 2, f"expected exit 2 for rec pack --out -:\n{r_pk.stdout}\n{r_pk.stderr}"


@pytest.mark.toolchain
def test_r2_concurrent_blob_materialization_and_compile_options_cache(tmp_path: Path) -> None:
    """Round-2 concurrency & caching regression: 4 dispatches sharing a format-2 `.blobs` chunk plus
    2 dispatches with identical MSL source and distinct `compile_options.preprocessor_macros`
    (`VAL=0` safe vs `VAL=1` OOB) under `--workers 4` produce zero blob/race errors, catch `oob-write`
    on `VAL=1`, and never cross-contaminate `VAL=0` via `airCache`."""
    import base64
    import hashlib
    import struct

    chunk = b"\x00" * 16
    kind = 0
    codec = 0
    digest16 = hashlib.sha256(bytes([kind]) + chunk).digest()[:16]
    blob_id = digest16.hex()
    header = digest16 + struct.pack("<IIBBH", len(chunk), len(chunk), kind, codec, 0)

    safe_src = (
        "#include <metal_stdlib>\nusing namespace metal;\n"
        "kernel void safe_blob_k(device int* out [[buffer(0)]], uint gid [[thread_position_in_grid]]) {\n"
        "  out[gid] = int(gid);\n"
        "}\n"
    )
    macro_src = (
        "#include <metal_stdlib>\nusing namespace metal;\n"
        "kernel void macro_k(device int* out [[buffer(0)]], uint gid [[thread_position_in_grid]]) {\n"
        "#if VAL\n"
        "  out[gid + 64] = int(gid);\n"
        "#else\n"
        "  out[gid] = int(gid);\n"
        "#endif\n"
        "}\n"
    )
    z16_b64 = base64.b64encode(bytes(16)).decode("ascii")
    dispatches = [
        {
            "seq": seq, "pid": 1, "epoch": 0, "kernel": "safe_blob_k", "source": safe_src,
            "dispatch_kind": "threads", "grid": [4, 1, 1], "threads_per_threadgroup": [4, 1, 1],
            "threadgroups_per_grid": [1, 1, 1],
            "buffers": [{"index": 0, "length": 16, "offset": 0, "data_valid": True,
                         "blob": {"id": blob_id, "start": 0, "len": 16}}],
        }
        for seq in (1, 2, 3, 4)
    ] + [
        {
            "seq": 5, "pid": 1, "epoch": 0, "kernel": "macro_k", "source": macro_src,
            "compile_options": {"preprocessor_macros": {"VAL": "0"}},
            "dispatch_kind": "threads", "grid": [4, 1, 1], "threads_per_threadgroup": [4, 1, 1],
            "threadgroups_per_grid": [1, 1, 1],
            "buffers": [{"index": 0, "length": 16, "offset": 0, "data_valid": True, "data": z16_b64}],
        },
        {
            "seq": 6, "pid": 1, "epoch": 0, "kernel": "macro_k", "source": macro_src,
            "compile_options": {"preprocessor_macros": {"VAL": "1"}},
            "dispatch_kind": "threads", "grid": [4, 1, 1], "threads_per_threadgroup": [4, 1, 1],
            "threadgroups_per_grid": [1, 1, 1],
            "buffers": [{"index": 0, "length": 16, "offset": 0, "data_valid": True, "data": z16_b64}],
        },
    ]
    rec = tmp_path / "r2_blobs.jsonl"
    rec.write_text("".join(json.dumps(d) + "\n" for d in dispatches), encoding="utf-8")
    Path(f"{rec}.blobs").write_bytes(header + chunk)

    r = _run_cli("analyze", str(rec), "--no-gpu", "--no-hazard", "--workers", "4", "--json")
    assert r.returncode == 1, f"expected exit 1 for VAL=1 oob-write:\n{r.stdout}\n{r.stderr}"
    j = json.loads(r.stdout.strip().splitlines()[-1])
    assert j.get("tool_failures") == [], j
    assert not any("blob" in str(n).lower() for n in (j.get("notes") or [])), j
    assert any(
        f.get("kind") == "oob-write"
        and f.get("tier") == "definite"
        and f.get("kernel") == "macro_k"
        and (f.get("seq") == 6 or (f.get("details") or {}).get("seq") == 6)
        for f in j["findings"]
    ), j
    assert not any(f.get("kernel") == "safe_blob_k" for f in j["findings"]), j
    assert not any(
        f.get("kernel") == "macro_k" and (f.get("seq") == 5 or (f.get("details") or {}).get("seq") == 5)
        for f in j["findings"]
    ), j


def test_r2_analyze_py_honest_checks_resign_copy_and_corrupt_seal_log(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    """Round-2 honesty & fail-closed checks:
    - `_analysis_from_json` preserves `checks.stage_a == "not_run"` and `checks.inter_dispatch == "incomplete"`
      without fabricating `"on"`/`"checked"`.
    - `airlean.recorder.record(..., resign_copy=True)` raises `ValueError`.
    - `verdictcheck` `verify_seals` fails closed (`ok: false`, non-empty `error`) on a corrupt JSON line
      in `AIRLEAN_SEAL_LOG`."""
    doc = {
        "findings": [],
        "checks": {"stage_a": "not_run", "inter_dispatch": "incomplete"},
        "coverage": {"launches": 1, "full": 1},
    }
    res = analyze_mod._analysis_from_json(doc, [], Options())
    assert res.coverage.gpu_validation == "not_run", res.coverage
    assert res.coverage.inter_dispatch == "incomplete", res.coverage

    with pytest.raises(ValueError, match="resign_copy"):
        recorder.record([sys.executable, "-c", "pass"], tmp_path / "resign.jsonl", resign_copy=True)

    corrupt_log = tmp_path / "corrupt_seals.jsonl"
    corrupt_log.write_text("{not valid json\n", encoding="utf-8")
    monkeypatch.setenv("AIRLEAN_SEAL_LOG", str(corrupt_log))
    req = {
        "op": "verify_seals",
        "findings": [{"tier": "definite", "kind": "oob-write", "kernel": "k0", "source": "sem", "line": 1}],
    }
    bin_path = leanexe.require(leanexe.PROD_BIN, "verdictcheck corrupt seal log")
    proc = subprocess.run(
        [str(bin_path), "verdictcheck"],
        input=json.dumps(req) + "\n",
        capture_output=True, text=True, timeout=30,
    )
    assert proc.returncode == 0, f"verdictcheck exited {proc.returncode}: {proc.stderr}"
    ans = json.loads(proc.stdout.strip().splitlines()[-1])
    assert ans.get("ok") is False and ans.get("error"), ans


def _make_ustar_header(name: str, size: int, typeflag: bytes) -> bytes:
    hdr = bytearray(512)
    nb = name.encode("ascii")
    hdr[0 : len(nb)] = nb
    hdr[100:108] = b"0000644\x00"
    hdr[108:116] = b"0000000\x00"
    hdr[116:124] = b"0000000\x00"
    hdr[124:136] = f"{size:011o}\x00".encode("ascii")
    hdr[136:148] = b"00000000000\x00"
    hdr[148:156] = b"        "
    hdr[156:157] = typeflag
    hdr[257:263] = b"ustar\x00"
    hdr[263:265] = b"00"
    chksum = sum(hdr)
    hdr[148:156] = f"{chksum:06o}\x00 ".encode("ascii")
    return bytes(hdr)


def _pad_tar_block(data: bytes) -> bytes:
    rem = len(data) % 512
    return data if rem == 0 else data + bytes(512 - rem)


def test_r3_rec_unpack_rejects_sparse_tar_typeflag_and_pax(tmp_path: Path) -> None:
    """Round-3 security: `airlean rec unpack` rejects both GNU sparse `typeflag == b'S'`
    and PAX `GNU.sparse.major=1` archives with exit 2 without creating `--out`."""
    import gzip

    # 1. typeflag == b'S'
    sparse_tf_tar = _make_ustar_header("bomb.jsonl", 0, b"S") + bytes(1024)
    arch_tf = tmp_path / "sparse_typeflag.tar.gz"
    arch_tf.write_bytes(gzip.compress(sparse_tf_tar))
    out_tf = tmp_path / "unpacked_tf"
    r1 = _run_cli("rec", "unpack", str(arch_tf), "--out", str(out_tf))
    assert r1.returncode == 2, f"expected exit 2:\n{r1.stdout}\n{r1.stderr}"
    assert "disallowed tar typeflag byte 83" in (r1.stdout + r1.stderr)
    assert not out_tf.exists()

    # 2. PAX header with GNU.sparse.major=1
    rec_raw = b"GNU.sparse.major=1\n"
    pax_rec = f"{len(rec_raw) + 3} ".encode("ascii") + rec_raw
    pax_tar = (
        _make_ustar_header("PaxHeader/bomb", len(pax_rec), b"x")
        + _pad_tar_block(pax_rec)
        + _make_ustar_header("bomb.jsonl", 0, b"0")
        + bytes(1024)
    )
    arch_pax = tmp_path / "sparse_pax.tar.gz"
    arch_pax.write_bytes(gzip.compress(pax_tar))
    out_pax = tmp_path / "unpacked_pax"
    r2 = _run_cli("rec", "unpack", str(arch_pax), "--out", str(out_pax))
    assert r2.returncode == 2, f"expected exit 2:\n{r2.stdout}\n{r2.stderr}"
    assert "GNU.sparse" in (r2.stdout + r2.stderr)
    assert not out_pax.exists()


def test_r3_env_out_rejects_newline_injection() -> None:
    """Round-3 security: `airlean env --out` rejects newline command-injection paths with exit 2."""
    r = _run_cli("env", "--out", "x\nid\n#.jsonl")
    assert r.returncode == 2, f"expected exit 2:\n{r.stdout}\n{r.stderr}"
    assert "control characters" in (r.stdout + r.stderr).lower()


def test_r3_init_ci_detects_mlx_and_emits_v2_workflow(tmp_path: Path) -> None:
    """Round-3 CLI: `airlean init --ci` detects MLX + pytest and generates a clean v2 workflow
    with `runs-on: macos-15`, `qwopqwop200/AIRLean@v2`, and no dead `[kernel]` or `docs/xcode.md`."""
    (tmp_path / "pyproject.toml").write_text(
        '[project]\nname = "demo-mlx"\ndependencies = ["mlx", "pytest"]\n',
        encoding="utf-8",
    )
    r = _run_cli("init", "--ci", "--dir", str(tmp_path))
    assert r.returncode == 0, f"init --ci failed:\n{r.stdout}\n{r.stderr}"
    toml_txt = (tmp_path / ".airlean.toml").read_text(encoding="utf-8")
    assert "mlx" in toml_txt.lower(), toml_txt
    assert "[kernel]" not in toml_txt, toml_txt
    assert "docs/xcode.md" not in toml_txt, toml_txt
    wf = tmp_path / ".github" / "workflows" / "airlean.yml"
    assert wf.is_file(), f"missing workflow file: {wf}"
    wf_txt = wf.read_text(encoding="utf-8")
    assert "runs-on: macos-15" in wf_txt, wf_txt
    assert "qwopqwop200/AIRLean@v2" in wf_txt, wf_txt
    assert "docs/xcode.md" not in wf_txt, wf_txt
    assert "[kernel]" not in wf_txt, wf_txt


def test_r3_report_format_ping_rejected(tmp_path: Path) -> None:
    """Round-3 CLI: `airlean report --format ping` rejects internal RPC op name with exit 2."""
    doc = tmp_path / "findings.json"
    doc.write_text(
        json.dumps({
            "schema": "airlean-findings", "schema_version": 1, "airlean_version": "2.0.0",
            "exit_code": 0, "notes": [], "stats": {}, "findings": [], "not_analysed": [],
            "coverage": {"launches": 0, "full": 0, "sampled": 0, "time_limited": 0,
                         "represented": 0, "not_analysed": {}},
        }),
        encoding="utf-8",
    )
    r = _run_cli("report", str(doc), "--format", "ping")
    assert r.returncode == 2, f"expected exit 2:\n{r.stdout}\n{r.stderr}"
    assert "unknown format" in (r.stdout + r.stderr).lower()


def test_r3_record_zero_dispatches_exits_3_ok_false(tmp_path: Path) -> None:
    """Round-3 honesty: `airlean record` on a command with 0 Metal dispatches exits 3 and emits `ok: false`."""
    out = tmp_path / "empty.jsonl"
    r = _run_cli("record", str(out), "--", sys.executable, "-c", "pass")
    assert r.returncode == 3, f"expected exit 3:\n{r.stdout}\n{r.stderr}"
    j = json.loads(r.stdout.strip().splitlines()[-1])
    assert j.get("ok") is False, j
    assert j.get("dispatches") == 0, j


def test_r3_kernel_grid_bogus_exits_2(tmp_path: Path) -> None:
    """Round-3 CLI: `airlean kernel --grid bogus` fails strictly with exit 2."""
    shader = tmp_path / "k.metal"
    shader.write_text(
        "#include <metal_stdlib>\nusing namespace metal;\nkernel void k(device int* x [[buffer(0)]]) { x[0] = 1; }\n",
        encoding="utf-8",
    )
    r = _run_cli("kernel", str(shader), "--grid", "bogus")
    assert r.returncode == 2, f"expected exit 2:\n{r.stdout}\n{r.stderr}"
    assert "--grid" in (r.stdout + r.stderr)


def test_r3_verify_json_bool_does_not_overwrite_cert(tmp_path: Path) -> None:
    """Round-3 CLI: `airlean verify --json cert1.json cert2.json` treats `--json` as bool flag
    and validates both certificates without overwriting `cert1.json`."""
    cert = {
        "schema": "airlean-witness", "schema_version": 2, "decider": "fuzzcheck",
        "finding": {"kind": "numeric", "tier": "confirmed", "kernel": "k", "source": "fuzz"},
        "payload": {"request": "id=0 op=torch.right_shift dt=int32 odt=int32 gpu=-12 ref=-1 x=-12 y=32"},
    }
    cert_txt = json.dumps(cert)
    c1 = tmp_path / "cert1.json"
    c2 = tmp_path / "cert2.json"
    c1.write_text(cert_txt, encoding="utf-8")
    c2.write_text(cert_txt, encoding="utf-8")
    r = _run_cli("verify", "--json", str(c1), str(c2))
    assert r.returncode == 0, f"expected exit 0:\n{r.stdout}\n{r.stderr}"
    assert c1.read_text(encoding="utf-8") == cert_txt
    assert c2.read_text(encoding="utf-8") == cert_txt
    j = json.loads(r.stdout.strip().splitlines()[-1])
    assert j.get("ok") is True, j
    assert len(j.get("results", [])) == 2, j


def test_r3_rec_pack_redact_weights_omits_blobs(tmp_path: Path) -> None:
    """Round-3 privacy: `airlean rec pack --redact-weights` omits `.blobs` from the archive
    and marks `weights_redacted: true` and `blobs_omitted: true` in `pack-manifest.json`."""
    import tarfile

    rec = tmp_path / "run.jsonl"
    rec.write_text(json.dumps({"seq": 0, "kernel": "k", "buffers": []}) + "\n", encoding="utf-8")
    Path(f"{rec}.blobs").write_bytes(b"SECRET_WEIGHTS_PAYLOAD" * 8)
    out = tmp_path / "run_redacted.tar.gz"
    r = _run_cli("rec", "pack", str(rec), "--redact-weights", "--out", str(out))
    assert r.returncode == 0, f"rec pack failed:\n{r.stdout}\n{r.stderr}"
    with tarfile.open(out, "r:gz") as tf:
        names = tf.getnames()
        assert not any(n.endswith(".blobs") for n in names), names
        manifest_names = [n for n in names if n.endswith("pack-manifest.json")]
        assert len(manifest_names) == 1, names
        mf = tf.extractfile(manifest_names[0])
        assert mf is not None
        manifest = json.loads(mf.read().decode("utf-8"))
    assert manifest.get("weights_redacted") is True, manifest
    assert manifest.get("blobs_omitted") is True, manifest


def test_r4_audit_guards_catch_guillemet_mk_swallowed_and_test_bypasses(tmp_path: Path) -> None:
    """Round-4 audit guard tests: verify `scripts/audit.py` catches guillemet status/decider
    bypasses, positional/anonymous seal constructors, non-literal `decider :=`, typed/wrapped
    error swallowing (including `createDirAll`), constant-true assertions, loose `rc in (...)`,
    multi-statement no-op `except` bodies, and `from pytest import skip, mark`."""
    import importlib.util

    spec = importlib.util.spec_from_file_location("airlean_audit_r4", ROOT / "scripts" / "audit.py")
    assert spec and spec.loader
    audit_mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(audit_mod)

    # 1. Guillemet CheckStatus.«passed» and .«passed»
    t1 = tmp_path / "t_status_r4"
    p_nc = t1 / "lean" / "Cmd" / "BadStatus.lean"
    p_nc.parent.mkdir(parents=True)
    p_nc.write_text(
        "def badGuillemet := { stageA := .«passed» }\n"
        "def badQualGuillemet := { stageB := CheckStatus.«passed» }\n",
        encoding="utf-8",
    )
    e1 = audit_mod._check_pipeline_status_integrity(t1)
    assert any("badGuillemet" in e for e in e1), e1
    assert any("badQualGuillemet" in e for e in e1), e1

    # 2. Seal.Record.mk, «decider» :=, anonymous seal ctor, and non-literal decider :=
    t2 = tmp_path / "t_seal_r4"
    p_seal = t2 / "lean" / "Cmd" / "BadSeal.lean"
    p_seal.parent.mkdir(parents=True)
    p_seal.write_text(
        'def badMk := Seal.Record.mk "airlean-check" "sem" "oob" "definite" "k" none "" "" none none\n'
        'def badGuill := { «decider» := "verdictcheck" }\n'
        'def badAnon : Seal.Record := ⟨"airlean-check", "sem", "oob"⟩\n'
        "def badExpr (d : String) := { decider := d }\n",
        encoding="utf-8",
    )
    e2 = audit_mod._check_seal_provenance(t2)
    assert any("Seal.Record.mk" in e for e in e2), e2
    assert any('decider := "verdictcheck"' in e for e in e2), e2
    assert any("anonymous seal constructor" in e for e in e2), e2
    assert any("non-literal `decider :=`" in e and "badExpr" in e for e in e2), e2

    # 3. Typed/wrapped swallowed errors + createDirAll no longer exempted + removeFile still allowed
    t3 = tmp_path / "t_swallow_r4"
    p_sw = t3 / "lean" / "Cmd" / "BadSwallow.lean"
    p_sw.parent.mkdir(parents=True)
    p_sw.write_text(
        "def badParenUnit : IO Unit := do\n  try pure () catch e => pure (())\n"
        "def badTypedNone : IO (Option Nat) := do\n  try pure none catch e : IO.Error => pure Option.none\n"
        "def badTypedWild : IO Unit := do\n  try pure () catch _ : IO.Error => pure ()\n"
        "def badZero : IO Nat := do\n  try pure 1 catch e => pure 0\n"
        "def badArrEmpty : IO (Array Nat) := do\n  try pure #[] catch e => pure Array.empty\n"
        "def badArrEmptyParen : IO (Array Nat) := do\n  try pure #[] catch e => pure (Array.empty)\n"
        "def badPipeNone : IO (Option Nat) := do\n  try pure none catch e => pure <| none\n"
        "def badBindUnit : IO Unit := do\n  try pure () catch e => do let _ := e; pure ()\n"
        "def badCreateDir (d : String) : IO Unit := do\n  try IO.FS.createDirAll d catch _ => pure ()\n"
        "def goodCleanup (f : String) : IO Unit := do\n  try IO.FS.removeFile f catch _ => pure ()\n",
        encoding="utf-8",
    )
    e3 = audit_mod._check_no_swallowed_errors(t3)
    for fn in (
        "badParenUnit",
        "badTypedNone",
        "badTypedWild",
        "badZero",
        "badArrEmpty",
        "badArrEmptyParen",
        "badPipeNone",
        "badBindUnit",
        "badCreateDir",
    ):
        assert any(fn in e for e in e3), (fn, e3)
    assert not any("goodCleanup" in e for e in e3), e3

    # 4. Constant-true assertions, loose rc in (...), multi-stmt no-op except, from pytest import
    t4 = tmp_path / "t_tests_r4"
    p_tst = t4 / "tests" / "test_bypass.py"
    p_tst.parent.mkdir(parents=True)
    p_tst.write_text(
        "from pytest import skip, mark\n"
        "@mark.skip(reason='bypass')\n"
        "def test_bypasses(rc):\n"
        "    assert 1 == 1\n"
        "    assert not False\n"
        "    assert 0 == 0\n"
        "    assert rc in (0, 1)\n"
        "    try:\n"
        "        pass\n"
        "    except Exception:\n"
        "        pass\n"
        "        pass\n"
        "    try:\n"
        "        pass\n"
        "    except Exception as e:\n"
        "        _ = e\n",
        encoding="utf-8",
    )
    e4 = audit_mod._check_test_integrity(t4)
    assert any("assert 1 == 1" in e for e in e4), e4
    assert any("assert not False" in e for e in e4), e4
    assert any("assert 0 == 0" in e for e in e4), e4
    assert any("loose `returncode in" in e for e in e4), e4
    assert any("pass; pass" in e for e in e4), e4
    assert any("_ = e" in e for e in e4), e4
    assert any("from pytest import skip" in e for e in e4), e4
    assert any("@mark.skip" in e for e in e4), e4


def test_r4_rec_unpack_rejects_pax_size_desync_forward_and_inverse(tmp_path: Path) -> None:
    """Round-4 security: `airlean rec unpack` rejects both forward (`size=512`, octal `0`) and
    inverse (`size=0`, octal `2048`) PAX size-desync hidden-symlink archives with exit 2."""
    import gzip

    def _pax_rec(kv: str) -> bytes:
        body = f"{kv}\n".encode("ascii")
        n = len(body) + 2
        while len(f"{n} ".encode("ascii") + body) != n:
            n = len(f"{n} ".encode("ascii") + body)
        return f"{n} ".encode("ascii") + body

    fake_symlink = _make_ustar_header("evil_link", 0, b"2")

    # Forward desync: PAX size=512 overrides ustar octal size=0, hiding fake_symlink past payload
    pax_fwd = _pax_rec("size=512")
    fwd_tar = (
        _make_ustar_header("PaxHeaders/fwd", len(pax_fwd), b"x")
        + _pad_tar_block(pax_fwd)
        + _make_ustar_header("real.jsonl", 0, b"0")
        + bytes(512)
        + fake_symlink
        + bytes(1024)
    )
    fwd_arch = tmp_path / "pax_fwd_desync.tar.gz"
    fwd_arch.write_bytes(gzip.compress(fwd_tar))
    out_fwd = tmp_path / "out_fwd"
    r_fwd = _run_cli("rec", "unpack", str(fwd_arch), "--out", str(out_fwd))
    assert r_fwd.returncode == 2, f"expected exit 2:\n{r_fwd.stdout}\n{r_fwd.stderr}"
    assert not out_fwd.exists()

    # Inverse desync: PAX size=0 overrides ustar octal size=2048, exposing fake_symlink immediately
    pax_inv = _pax_rec("size=0")
    inv_tar = (
        _make_ustar_header("PaxHeaders/inv", len(pax_inv), b"x")
        + _pad_tar_block(pax_inv)
        + _make_ustar_header("real.jsonl", 2048, b"0")
        + fake_symlink
        + bytes(1024)
    )
    inv_arch = tmp_path / "pax_inv_desync.tar.gz"
    inv_arch.write_bytes(gzip.compress(inv_tar))
    out_inv = tmp_path / "out_inv"
    r_inv = _run_cli("rec", "unpack", str(inv_arch), "--out", str(out_inv))
    assert r_inv.returncode == 2, f"expected exit 2:\n{r_inv.stdout}\n{r_inv.stderr}"
    assert not out_inv.exists()


def test_r4_untrusted_kernel_blocks_etc_passwd_include(tmp_path: Path) -> None:
    """Round-4 security: `airlean analyze --untrusted --no-gpu` sandboxes Metal compilation so
    `#include "/etc/passwd"` cannot leak host passwd contents into stdout or stderr."""
    rec = tmp_path / "evil_include.jsonl"
    src = (
        '#include "/etc/passwd"\n'
        "#include <metal_stdlib>\n"
        "using namespace metal;\n"
        "kernel void k(device int *a [[buffer(0)]]) { a[0] = 1; }\n"
    )
    rec.write_text(
        json.dumps({
            "seq": 0,
            "pid": 1,
            "epoch": 1,
            "kernel": "k",
            "library_kind": "source",
            "source": src,
            "grid": [1, 1, 1],
            "threads_per_threadgroup": [1, 1, 1],
            "buffers": [{"index": 0, "length": 4, "offset": 0, "data_valid": True}],
        }) + "\n",
        encoding="utf-8",
    )
    meta = Path(f"{rec}.meta.jsonl")
    meta.write_text(
        json.dumps({"phase": "start", "format": "airlean-recording", "format_version": "2.5", "pid": 1, "epoch": 1}) + "\n"
        + json.dumps({"phase": "exit", "dispatches": 1, "command_buffers": 1, "pid": 1, "epoch": 1}) + "\n",
        encoding="utf-8",
    )
    r = _run_cli("analyze", str(rec), "--untrusted", "--no-gpu", "--json")
    combined = r.stdout + r.stderr
    assert "root:*:0:0" not in combined, combined
    assert "User Database" not in combined, combined
    assert r.returncode == 4, f"expected tool failure (exit 4) under sandbox-exec:\n{r.stdout}\n{r.stderr}"


def test_r4_cli_rejects_json_false_huge_grid_and_version_bogus(tmp_path: Path) -> None:
    """Round-4 CLI strictness: reject `--json=false` without creating `./false`, reject huge
    overflowing `--grid`, and reject trailing unknown flags after `--version`."""
    r_ver_json = subprocess.run(
        [sys.executable, "-m", "airlean", "verify", "--json=false"],
        cwd=tmp_path,
        capture_output=True,
        text=True,
        timeout=60,
    )
    assert r_ver_json.returncode == 2, f"expected exit 2:\n{r_ver_json.stdout}\n{r_ver_json.stderr}"
    assert not (tmp_path / "false").exists()

    metal = tmp_path / "k.metal"
    metal.write_text(
        "#include <metal_stdlib>\nusing namespace metal;\n"
        "kernel void k(device int *out [[buffer(0)]]) { out[0] = 0; }\n",
        encoding="utf-8",
    )
    r_grid = _run_cli("kernel", str(metal), "--kernel", "k", "--grid", "1000000000x1000000000x1000000000")
    assert r_grid.returncode == 2, f"expected exit 2:\n{r_grid.stdout}\n{r_grid.stderr}"
    assert "exceeds synthetic cap" in (r_grid.stdout + r_grid.stderr)

    r_ver = _run_cli("--version", "--bogus")
    assert r_ver.returncode == 2, f"expected exit 2:\n{r_ver.stdout}\n{r_ver.stderr}"


def test_r4_kernel_and_stream_json_have_findings_v1_required_fields(tmp_path: Path) -> None:
    """Round-4 schema parity: `airlean kernel --json` and `airlean stream --json` emit every
    required top-level key from `docs/schema/findings-v1.json`."""
    required = set(json.loads((ROOT / "docs" / "schema" / "findings-v1.json").read_text(encoding="utf-8"))["required"])
    metal = tmp_path / "clean.metal"
    metal.write_text(
        "#include <metal_stdlib>\nusing namespace metal;\n"
        "kernel void k(device int *out [[buffer(0)]], uint gid [[thread_position_in_grid]]) {\n"
        "  if (gid == 0) out[0] = 42;\n}\n",
        encoding="utf-8",
    )
    rk = _run_cli("kernel", str(metal), "--kernel", "k", "--grid", "1", "--threadgroup", "1", "--no-gpu", "--json")
    assert rk.returncode == 0, f"kernel failed:\n{rk.stdout}\n{rk.stderr}"
    jk = json.loads(rk.stdout.strip().splitlines()[-1])
    assert required <= set(jk), f"missing keys in kernel JSON: {sorted(required - set(jk))}"
    assert jk["schema"] == "airlean-findings"
    assert jk["schema_version"] == 1

    seg_dir = tmp_path / "segs"
    seg_dir.mkdir()
    rs = _run_cli("stream", str(seg_dir), "--json")
    assert rs.returncode == 0, f"stream failed:\n{rs.stdout}\n{rs.stderr}"
    js = json.loads(rs.stdout.strip().splitlines()[-1])
    assert required <= set(js), f"missing keys in stream JSON: {sorted(required - set(js))}"
    assert js["schema"] == "airlean-findings"
    assert js["schema_version"] == 1


def test_r4_release_script_smoke(capsys: pytest.CaptureFixture[str]) -> None:
    """Round-4 release check: `scripts/release.py` imports cleanly, parses CLI args, emits
    CycloneDX 1.5 SBOM metadata, supports `homebrew`, and carries zero stale `.vsix`/`vscode` text."""
    import importlib.util

    rel_path = ROOT / "scripts" / "release.py"
    src = rel_path.read_text(encoding="utf-8")
    for stale in (".vsix", "vscode"):
        assert stale not in src.lower(), f"stale token {stale!r} in scripts/release.py"

    spec = importlib.util.spec_from_file_location("airlean_release_smoke", rel_path)
    assert spec and spec.loader
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)

    assert mod.main(["--help"]) == 0
    help_err = capsys.readouterr().err
    assert "usage: release.py" in help_err and "homebrew" in help_err
    assert mod.main(["unknown-cmd"]) == 2
    assert isinstance(mod.resolve_source_date_epoch(ROOT), int)
    rewritten = mod.rewrite_readme_for_pypi("[doc](docs/usage.md)", "v2.0.0")
    assert "https://github.com/qwopqwop200/AIRLean/blob/v2.0.0/docs/usage.md" in rewritten
    sbom = mod.build_sbom(ROOT, artifacts=())
    assert sbom["bomFormat"] == "CycloneDX"
    assert sbom["specVersion"] == "1.5"


def test_r4_analyze_options_rejects_callbacks_and_diffexec_no_gpu(tmp_path: Path) -> None:
    """Round-4 Python API honesty: `airlean.analyze.Options` rejects non-default `progress=`/`log=`
    callbacks and `gpu=False, diffexec=True` with `UsageError`."""
    from airlean.analyze import Options, analyse
    from airlean.errors import UsageError

    rec = tmp_path / "dummy.jsonl"
    rec.write_text("", encoding="utf-8")

    with pytest.raises(UsageError, match="progress"):
        analyse(rec, Options(progress=lambda *_a, **_kw: None))
    with pytest.raises(UsageError, match="log"):
        analyse(rec, Options(log=lambda _msg: None))
    with pytest.raises(UsageError, match="diffexec"):
        analyse(rec, Options(gpu=False, diffexec=True))


# --- Round-5 final regressions ---


def test_r5_rec_unpack_rejects_schily_realsize_and_leading_nul_octal(tmp_path: Path) -> None:
    """Round-5 security: `airlean rec unpack` rejects PAX `SCHILY.realsize` and leading-NUL
    octal size headers with exit 2 and without creating `--out`."""
    import gzip

    def _pax_rec(kv: str) -> bytes:
        body = f"{kv}\n".encode("ascii")
        n = len(body) + 2
        while len(f"{n} ".encode("ascii") + body) != n:
            n = len(f"{n} ".encode("ascii") + body)
        return f"{n} ".encode("ascii") + body

    # (a) PAX SCHILY.realsize=10485760
    pax_rs = _pax_rec("SCHILY.realsize=10485760")
    tar_rs = (
        _make_ustar_header("PaxHeaders/rs", len(pax_rs), b"x")
        + _pad_tar_block(pax_rs)
        + _make_ustar_header("real.jsonl", 0, b"0")
        + bytes(1024)
    )
    arch_rs = tmp_path / "schily_realsize.tar.gz"
    arch_rs.write_bytes(gzip.compress(tar_rs))
    out_rs = tmp_path / "out_rs"
    r_rs = _run_cli("rec", "unpack", str(arch_rs), "--out", str(out_rs))
    assert r_rs.returncode == 2, f"expected exit 2:\n{r_rs.stdout}\n{r_rs.stderr}"
    assert "realsize" in (r_rs.stdout + r_rs.stderr).lower()
    assert not out_rs.exists()

    # (b) Leading-NUL octal size field with valid header checksum
    hdr = bytearray(_make_ustar_header("real.jsonl", 0, b"0"))
    hdr[124:136] = b"\x000000000000\x00"
    hdr[148:156] = b" " * 8
    chksum = sum(hdr)
    hdr[148:156] = f"{chksum:06o}\x00 ".encode("ascii")
    tar_nul = bytes(hdr) + bytes(1024)
    arch_nul = tmp_path / "leading_nul_octal.tar.gz"
    arch_nul.write_bytes(gzip.compress(tar_nul))
    out_nul = tmp_path / "out_nul"
    r_nul = _run_cli("rec", "unpack", str(arch_nul), "--out", str(out_nul))
    assert r_nul.returncode == 2, f"expected exit 2:\n{r_nul.stdout}\n{r_nul.stderr}"
    assert "size" in (r_nul.stdout + r_nul.stderr).lower()
    assert not out_nul.exists()


def test_r5_untrusted_allow_gpu_refuses_escaped_metallib(tmp_path: Path) -> None:
    """Round-5 security: `airlean analyze --untrusted --allow-gpu` refuses a `library_path`
    escaping the recording's `libs/` folder (`../evil.metallib`) with exit 3, `stage_a == not_run`,
    `replayed == 0`, and non-empty `untrusted`."""
    sub = tmp_path / "sub"
    sub.mkdir()
    rec = sub / "rec.jsonl"
    rec.write_text(
        json.dumps({
            "seq": 0,
            "pid": 1,
            "epoch": 1,
            "kernel": "k",
            "library_kind": "metallib",
            "library_path": "../evil.metallib",
            "dispatch_kind": "threads",
            "grid": [1, 1, 1],
            "threads_per_threadgroup": [1, 1, 1],
            "buffers": [{"index": 0, "length": 4, "offset": 0, "data_valid": True, "data": "AAAAAA=="}],
        }) + "\n",
        encoding="utf-8",
    )
    Path(f"{rec}.meta.jsonl").write_text(
        json.dumps({"phase": "start", "format": "airlean-recording", "format_version": "2.5", "pid": 1, "epoch": 1}) + "\n"
        + json.dumps({"phase": "exit", "dispatches": 1, "command_buffers": 1, "pid": 1, "epoch": 1}) + "\n",
        encoding="utf-8",
    )
    r = _run_cli("analyze", str(rec), "--untrusted", "--allow-gpu", "--no-sem", "--no-hazard", "--json")
    assert r.returncode == 3, f"expected exit 3:\n{r.stdout}\n{r.stderr}"
    j = json.loads(r.stdout)
    assert j["checks"]["stage_a"] == "not_run", j
    assert j["gpu_replay"]["replayed"] == 0, j
    assert len(j["untrusted"]) > 0, j


def test_r5_audit_guards_catch_leaneval_paren_catch_ns_collision_and_pytest_alias(tmp_path: Path) -> None:
    """Round-5 audit guard tests: verify `scripts/audit.py` catches `leaneval` anonymous seal
    constructors, guillemet `Seal.Record.«mk»` / `«appendRecord»`, unqualified `appendRecord` after
    `open ...Seal`, parenthesized typed catches, `pure (id ())`/`pure (0 + 0)`/`pure String.empty`,
    namespace-colliding `decideReplayStageStatus`, concatenated `"not yet " ++ "implemented"`,
    `import pytest as pt` skips/xfails, `range(...)` / chained `rc` comparisons, `bool(True)`, and
    compound constant-true `and` assertions."""
    import importlib.util

    spec = importlib.util.spec_from_file_location("airlean_audit_r5", ROOT / "scripts" / "audit.py")
    assert spec and spec.loader
    audit_mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(audit_mod)

    # 1. Seal provenance: leaneval anon ctor, guillemet mk/Seal/appendRecord, unqualified appendRecord
    t1 = tmp_path / "t_seal_r5"
    p_seal = t1 / "lean" / "Cmd" / "BadSealR5.lean"
    p_seal.parent.mkdir(parents=True)
    p_seal.write_text(
        "open AIRLean.Verdict.Seal in\n"
        'def badAnonEval : Seal.Record := ⟨"leaneval", "sem", "oob"⟩\n'
        'def badMk1 := Seal.Record.«mk» "airlean-check" "sem" "oob"\n'
        'def badMk2 := «Seal».Record.mk "airlean-check" "sem" "oob"\n'
        'def badMk3 := «Seal».«Record».«mk» "airlean-check" "sem" "oob"\n'
        "def badOpenAppend := appendRecord rec\n"
        "def badGuillAppend := Seal.«appendRecord» rec\n",
        encoding="utf-8",
    )
    e1 = audit_mod._check_seal_provenance(t1)
    assert any("⟨\"leaneval\"" in e for e in e1), e1
    assert sum("Seal.Record.mk" in e for e in e1) >= 3, e1
    assert any("unqualified `appendRecord`" in e for e in e1), e1
    assert any("unapproved `Seal.appendRecord`" in e for e in e1), e1

    # 2. Swallowed errors: parenthesized typed catch, id (), 0 + 0, String.empty
    t2 = tmp_path / "t_swallow_r5"
    p_sw = t2 / "lean" / "Cmd" / "BadSwallowR5.lean"
    p_sw.parent.mkdir(parents=True)
    p_sw.write_text(
        "def badParenE : IO Unit := do\n  try pure () catch (e : IO.Error) => pure ()\n"
        "def badParenWild : IO Unit := do\n  try pure () catch (_ : IO.Error) => pure ()\n"
        "def badIdUnit : IO Unit := do\n  try pure () catch e => pure (id ())\n"
        "def badZeroPlusZero : IO Nat := do\n  try pure 1 catch e => pure (0 + 0)\n"
        "def badStrEmpty : IO String := do\n  try pure \"ok\" catch e => pure String.empty\n",
        encoding="utf-8",
    )
    e2 = audit_mod._check_no_swallowed_errors(t2)
    for fn in ("badParenE", "badParenWild", "badIdUnit", "badZeroPlusZero", "badStrEmpty"):
        assert any(fn in e for e in e2), (fn, e2)

    # 3. Pipeline status integrity: namespace collision + string-concatenated stub
    t3 = tmp_path / "t_status_r5"
    p_pipe = t3 / "lean" / "AIRLean" / "Native" / "Pipeline.lean"
    p_pipe.parent.mkdir(parents=True)
    p_pipe.write_text(
        "namespace AIRLean.Native.Pipeline\n"
        "namespace Evil; def decideReplayStageStatus : CheckStatus := .passed; end Evil\n"
        'def badConcat : String := "not yet " ++ "implemented"\n'
        "end AIRLean.Native.Pipeline\n",
        encoding="utf-8",
    )
    e3 = audit_mod._check_pipeline_status_integrity(t3)
    assert any("Evil.decideReplayStageStatus" in e for e in e3), e3
    assert any("not yet " in e and "implemented" in e for e in e3), e3

    # 4. Test integrity: import pytest as pt, range(...), chained rc compare, bool(True), compound and
    t4 = tmp_path / "t_tests_r5"
    p_tst = t4 / "tests" / "test_bypass_r5.py"
    p_tst.parent.mkdir(parents=True)
    p_tst.write_text(
        "import pytest as pt\n"
        "@pt.mark.skip(reason='bypass')\n"
        "@pt.mark.xfail(reason='bypass')\n"
        "def test_bypasses_r5(r, rc):\n"
        "    pt.skip('nope')\n"
        "    assert r.returncode in range(0, 5)\n"
        "    assert 0 <= rc <= 4\n"
        "    assert bool(True)\n"
        "    assert 1 == 1 and 2 == 2\n",
        encoding="utf-8",
    )
    e4 = audit_mod._check_test_integrity(t4)
    assert any("mark.skip" in e for e in e4), e4
    assert any("mark.xfail" in e for e in e4), e4
    assert any("pt.skip(" in e for e in e4), e4
    assert any("range(" in e for e in e4), e4
    assert any("chained `returncode`" in e for e in e4), e4
    assert any("bool(True)" in e for e in e4), e4
    assert any("1 == 1 and 2 == 2" in e for e in e4), e4


def test_r5_live_schemas_validate_explain_doctor_stream_diff_diagnose(tmp_path: Path) -> None:
    """Round-5 schema parity: live `airlean-bin cli` outputs for `doctor`, `stream`, `diff`,
    `diagnose`, and `explain` validate cleanly against `docs/schema/{doctor,stream,diff,diagnostics,explain}-v1.json`."""
    import base64

    def _check_type(val: object, spec_t: object) -> bool:
        types = spec_t if isinstance(spec_t, list) else [spec_t]
        for t in types:
            if t == "null" and val is None:
                return True
            if t == "boolean" and isinstance(val, bool):
                return True
            if t == "integer" and isinstance(val, int) and not isinstance(val, bool):
                return True
            if t == "number" and isinstance(val, (int, float)) and not isinstance(val, bool):
                return True
            if t == "string" and isinstance(val, str):
                return True
            if t == "array" and isinstance(val, list):
                return True
            if t == "object" and isinstance(val, dict):
                return True
        return False

    def _resolve_ref(ref: str, root_schema: dict) -> dict:
        assert ref.startswith("#/"), ref
        node: object = root_schema
        for part in ref[2:].split("/"):
            assert isinstance(node, dict) and part in node, f"broken $ref {ref}"
            node = node[part]
        assert isinstance(node, dict)
        return node

    def _validate(val: object, schema: dict, root_schema: dict, path: str = "$") -> list[str]:
        errs: list[str] = []
        if "$ref" in schema:
            return _validate(val, _resolve_ref(schema["$ref"], root_schema), root_schema, path)
        if "oneOf" in schema:
            matches = sum(1 for sub in schema["oneOf"] if not _validate(val, sub, root_schema, path))
            if matches != 1:
                errs.append(f"{path}: matched {matches} oneOf branches (expected 1)")
            return errs
        if "const" in schema and val != schema["const"]:
            errs.append(f"{path}: got {val!r}, expected const {schema['const']!r}")
        if "enum" in schema and val not in schema["enum"]:
            errs.append(f"{path}: got {val!r}, expected one of {schema['enum']!r}")
        if "type" in schema and not _check_type(val, schema["type"]):
            errs.append(f"{path}: got {type(val).__name__} ({val!r}), expected {schema['type']!r}")
            return errs
        if isinstance(val, (int, float)) and not isinstance(val, bool):
            if "minimum" in schema and val < schema["minimum"]:
                errs.append(f"{path}: {val} < minimum {schema['minimum']}")
        if isinstance(val, dict):
            for req in schema.get("required", ()):
                if req not in val:
                    errs.append(f"{path}: missing required key {req!r}")
            props = schema.get("properties", {})
            for k, v in val.items():
                if k in props:
                    errs.extend(_validate(v, props[k], root_schema, f"{path}.{k}"))
                elif isinstance(schema.get("additionalProperties"), dict):
                    errs.extend(_validate(v, schema["additionalProperties"], root_schema, f"{path}.{k}"))
                elif schema.get("additionalProperties") is False:
                    errs.append(f"{path}: unexpected key {k!r}")
        if isinstance(val, list) and isinstance(schema.get("items"), dict):
            for idx, item in enumerate(val):
                errs.extend(_validate(item, schema["items"], root_schema, f"{path}[{idx}]"))
        return errs

    def _load_schema(name: str) -> dict:
        return json.loads((ROOT / "docs" / "schema" / name).read_text(encoding="utf-8"))

    bin_path = str(ROOT / "lean" / ".lake" / "build" / "bin" / "airlean-bin")

    # 1. doctor --json
    r_doc = subprocess.run([bin_path, "cli", "doctor", "--json"], capture_output=True, text=True, timeout=60)
    j_doc = json.loads(r_doc.stdout)
    assert r_doc.returncode == (0 if j_doc["ok"] else 1), (r_doc.returncode, r_doc.stdout, r_doc.stderr)
    assert _validate(j_doc, (s := _load_schema("doctor-v1.json")), s) == []

    # 2. stream --json
    seg_dir = tmp_path / "segs"
    seg_dir.mkdir()
    r_str = subprocess.run([bin_path, "cli", "stream", str(seg_dir), "--json"], capture_output=True, text=True, timeout=60)
    assert r_str.returncode == 0, f"{r_str.stdout}\n{r_str.stderr}"
    j_str = json.loads(r_str.stdout)
    assert _validate(j_str, (s := _load_schema("stream-v1.json")), s) == []

    # 3. diff --json
    f_doc = {
        "schema": "airlean-findings", "schema_version": 1, "airlean_version": "2.0.0",
        "environment": {}, "cwd": "/", "exit_code": 0, "notes": [],
        "stats": {"dispatches": 1, "analysed": 1, "full": 1, "partial": 0, "skipped": 0,
                  "confirmed": 0, "definite": 0, "suspect": 0},
        "coverage": {"full_ratio": 1.0, "recording_gaps": [], "crashed": False,
                     "gpu_validation": "not_run", "inter_dispatch": "not_run"},
        "findings": [], "not_analysed": [],
    }
    f1 = tmp_path / "f1.json"
    f2 = tmp_path / "f2.json"
    f1.write_text(json.dumps(f_doc), encoding="utf-8")
    f2.write_text(json.dumps(f_doc), encoding="utf-8")
    r_diff = subprocess.run([bin_path, "cli", "diff", str(f1), str(f2), "--json"], capture_output=True, text=True, timeout=60)
    assert r_diff.returncode == 0, f"{r_diff.stdout}\n{r_diff.stderr}"
    j_diff = json.loads(r_diff.stdout)
    assert _validate(j_diff, (s := _load_schema("diff-v1.json")), s) == []

    # 4. diagnose --json
    oob_src = (
        "#include <metal_stdlib>\nusing namespace metal;\n"
        "kernel void k_oob(device int *a [[buffer(0)]], uint gid [[thread_position_in_grid]]) {\n"
        "  a[gid + 100] = 1;\n}\n"
    )
    rec = tmp_path / "rec_oob.jsonl"
    rec.write_text(
        json.dumps({
            "seq": 0, "pid": 1, "epoch": 0, "kernel": "k_oob", "source": oob_src,
            "dispatch_kind": "threads", "grid": [4, 1, 1], "threads_per_threadgroup": [4, 1, 1],
            "buffers": [{"index": 0, "length": 16, "offset": 0, "data_valid": True,
                         "data": base64.b64encode(bytes(16)).decode()}],
        }) + "\n",
        encoding="utf-8",
    )
    r_diag = subprocess.run([bin_path, "cli", "diagnose", str(rec), "--json"], capture_output=True, text=True, timeout=60)
    assert r_diag.returncode == 0, f"{r_diag.stdout}\n{r_diag.stderr}"
    j_diag = json.loads(r_diag.stdout)
    assert _validate(j_diag, (s := _load_schema("diagnostics-v1.json")), s) == []

    # 5. explain --json (with a real finding -> validates `explain_v1`)
    r_exp = subprocess.run([bin_path, "cli", "explain", str(rec), "--seq", "0", "--json"], capture_output=True, text=True, timeout=60)
    assert r_exp.returncode == 0, f"{r_exp.stdout}\n{r_exp.stderr}"
    j_exp = json.loads(r_exp.stdout)
    assert "explain_v1" in j_exp, j_exp
    assert _validate(j_exp["explain_v1"], (s := _load_schema("explain-v1.json")), s) == []


def test_docs_prose_quality_guard_catches_slop_and_passes_repo(tmp_path: Path) -> None:
    """`scripts/audit.py` `_check_docs_prose_quality` enforces paper-grounded prose & structure
    checks (excess LLM vocab, rhetorical pivots, meta-signposting, participial tails, bold-lead
    bullet monotony, repeated sentence openers, prose semicolons, em-dashes, curly quotes, emojis,
    and `+ ` lists) while ignoring code fences, inline code, and HTML entities."""
    import importlib.util

    spec = importlib.util.spec_from_file_location("audit_docs_mod", ROOT / "scripts" / "audit.py")
    assert spec is not None and spec.loader is not None
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)

    assert mod._check_docs_prose_quality(ROOT) == []

    bad = tmp_path / "README.md"
    bad.write_text(
        "# Title\n\n"
        "This tool — seamlessly leverages a crucial tapestry of features; moreover it works.\n"
        "It is not just fast but serves as a paradigm, ensuring clarity.\n"
        "This document explains the setup as shown above.\n"
        "- **One.** First item.\n"
        "- **Two.** Second item.\n"
        "- **Three.** Third item.\n"
        "We run the check. We run the test. We run the build.\n"
        "+ bad list marker\n"
        "```bash\n"
        "# code fence — seamlessly; moreover allowed\n"
        "```\n"
        "Inline `— delve; crucial` &amp; HTML entities are allowed.\n",
        encoding="utf-8",
    )
    errs = mod._check_docs_prose_quality(tmp_path)
    joined = "\n".join(errs)
    assert "em-dash" in joined, joined
    assert "prose semicolon" in joined, joined
    assert "AI-slop phrase" in joined, joined
    assert "rhetorical-pivot cliché" in joined, joined
    assert "self-announcing signposting" in joined, joined
    assert "participial padding tail" in joined, joined
    assert "3+ consecutive bold-lead bullets" in joined, joined
    assert "3+ consecutive sentences repeat opener" in joined, joined
    assert "`+ `" in joined, joined
    assert not any(":12:" in e or ":14:" in e for e in errs), errs


# --- v2.1.0 E2E buggy/fixed tests ---


@pytest.mark.toolchain
def test_v21_standalone_texture_pingpong_race_buggy_and_fixed(tmp_path: Path) -> None:
    """Standalone `airlean kernel` proves a DEFINITE `race-texture` on a read/write texture
    ping-pong without a texture barrier and reports 0 findings once `mem_texture` barrier is added."""
    metal = tmp_path / "tex_pingpong.metal"
    metal.write_text(
        "#include <metal_stdlib>\n"
        "using namespace metal;\n"
        "kernel void tex_race_buggy(\n"
        "    texture2d<float, access::read_write> tex [[texture(0)]],\n"
        "    uint2 gid [[thread_position_in_grid]]) {\n"
        "  float4 v = tex.read(gid);\n"
        "  tex.write(v + 1.0f, uint2(gid.x ^ 1u, gid.y));\n"
        "}\n"
        "kernel void tex_race_fixed(\n"
        "    texture2d<float, access::read_write> tex [[texture(0)]],\n"
        "    uint2 gid [[thread_position_in_grid]]) {\n"
        "  float4 v = tex.read(gid);\n"
        "  threadgroup_barrier(mem_flags::mem_texture);\n"
        "  tex.write(v + 1.0f, uint2(gid.x ^ 1u, gid.y));\n"
        "}\n",
        encoding="utf-8",
    )

    rb = _run_cli(
        "kernel", str(metal), "--kernel", "tex_race_buggy",
        "--grid", "8,1,1", "--threadgroup", "8,1,1", "--no-gpu", "--json",
    )
    assert rb.returncode == 1, f"expected rc=1 for tex_race_buggy:\n{rb.stdout}\n{rb.stderr}"
    jb = json.loads(rb.stdout.strip().splitlines()[-1])
    buggy_findings = jb.get("findings") or []
    assert any(
        f.get("tier") == "definite"
        and f.get("kind") == "race"
        and (f.get("rule") == "race-texture" or (f.get("details") or {}).get("rule") == "race-texture")
        for f in buggy_findings
    ), jb

    rf = _run_cli(
        "kernel", str(metal), "--kernel", "tex_race_fixed",
        "--grid", "8,1,1", "--threadgroup", "8,1,1", "--no-gpu", "--json",
    )
    assert rf.returncode == 0, f"expected rc=0 for tex_race_fixed:\n{rf.stdout}\n{rf.stderr}"
    jf = json.loads(rf.stdout.strip().splitlines()[-1])
    assert jf.get("findings") == [], jf


@pytest.mark.toolchain
def test_v21_quad_uniform_and_mesh_check_buggy_and_fixed(tmp_path: Path) -> None:
    """Standalone `airlean kernel --std metal3.1` catches unconditional post-discard quad derivatives
    and implicit-LOD 2D sampling (while ignoring 1D and explicit-LOD samples), unconditional entry-block
    mesh output OOB writes (while ignoring conditional OOB), and multi-thread mesh primitive-count
    races (while ignoring effective 1-thread launches)."""
    metal = tmp_path / "quad_mesh_v21.metal"
    metal.write_text(
        "#include <metal_stdlib>\n"
        "using namespace metal;\n"
        "struct FragIn {\n"
        "  float4 pos [[position]];\n"
        "  float2 uv;\n"
        "};\n"
        "fragment float4 frag_buggy(\n"
        "    FragIn in [[stage_in]],\n"
        "    texture2d<float> tex [[texture(0)]],\n"
        "    sampler s [[sampler(0)]]) {\n"
        "  discard_fragment();\n"
        "  float dx = dfdx(in.uv.x);\n"
        "  float4 c = tex.sample(s, in.uv);\n"
        "  return c + float4(dx);\n"
        "}\n"
        "fragment float4 frag_1d_clean(\n"
        "    FragIn in [[stage_in]],\n"
        "    texture1d<float> tex1d [[texture(0)]],\n"
        "    sampler s [[sampler(0)]]) {\n"
        "  discard_fragment();\n"
        "  return tex1d.sample(s, in.uv.x);\n"
        "}\n"
        "fragment float4 frag_fixed(\n"
        "    FragIn in [[stage_in]],\n"
        "    texture2d<float> tex [[texture(0)]],\n"
        "    sampler s [[sampler(0)]]) {\n"
        "  discard_fragment();\n"
        "  return tex.sample(s, in.uv, level(0.0f));\n"
        "}\n"
        "fragment float4 frag_cond_suspect(\n"
        "    FragIn in [[stage_in]],\n"
        "    constant int& mode [[buffer(0)]]) {\n"
        "  if (mode == 999) {\n"
        "    discard_fragment();\n"
        "    return float4(dfdx(in.uv.x), 0.0f, 0.0f, 1.0f);\n"
        "  }\n"
        "  return float4(1.0f, 0.0f, 0.0f, 1.0f);\n"
        "}\n"
        "vertex float4 vert_pass(uint vid [[vertex_id]]) {\n"
        "  return float4(float(vid), 0.0f, 0.0f, 1.0f);\n"
        "}\n"
        "struct MVert {\n"
        "  float4 pos [[position]];\n"
        "};\n"
        "struct MPrim {\n"
        "  float4 color;\n"
        "};\n"
        "using TriMesh = mesh<MVert, MPrim, 4, 2, topology::triangle>;\n"
        "[[mesh]] void mesh_oob_buggy(TriMesh out_mesh) {\n"
        "  MVert v;\n"
        "  v.pos = float4(0.0f, 0.0f, 0.0f, 1.0f);\n"
        "  out_mesh.set_vertex(4, v);\n"
        "  out_mesh.set_primitive_count(3);\n"
        "}\n"
        "[[mesh]] void mesh_cond_clean(\n"
        "    TriMesh outMesh,\n"
        "    constant uint& count [[buffer(0)]]) {\n"
        "  if (count > 10u) {\n"
        "    outMesh.set_index(10, 10);\n"
        "  }\n"
        "}\n"
        "[[mesh]] void mesh_race_buggy(\n"
        "    TriMesh out_mesh,\n"
        "    uint lid [[thread_index_in_threadgroup]]) {\n"
        "  out_mesh.set_primitive_count(lid + 1u);\n"
        "}\n"
        "[[mesh]] void mesh_fixed(\n"
        "    TriMesh out_mesh,\n"
        "    uint lid [[thread_index_in_threadgroup]]) {\n"
        "  if (lid == 0u) {\n"
        "    MVert v;\n"
        "    v.pos = float4(0.0f, 0.0f, 0.0f, 1.0f);\n"
        "    out_mesh.set_vertex(0, v);\n"
        "    out_mesh.set_vertex(1, v);\n"
        "    out_mesh.set_vertex(2, v);\n"
        "    out_mesh.set_index(0, 0);\n"
        "    out_mesh.set_index(1, 1);\n"
        "    out_mesh.set_index(2, 2);\n"
        "    out_mesh.set_primitive_count(1u);\n"
        "  }\n"
        "}\n",
        encoding="utf-8",
    )

    def _run_shader(name: str, extra: tuple[str, ...] = ()) -> tuple[int, dict]:
        r = _run_cli(
            "kernel", str(metal), "--kernel", name, "--std", "metal3.1",
            "--no-gpu", "--json", *extra,
        )
        return r.returncode, json.loads(r.stdout.strip().splitlines()[-1])

    rc_fb, j_fb = _run_shader("frag_buggy")
    assert rc_fb == 1, j_fb
    fb_def = [
        f for f in (j_fb.get("findings") or [])
        if f.get("tier") == "definite" and f.get("kind") == "quad-derivative-after-discard"
    ]
    fb_callees = [(f.get("details") or {}).get("callee", "") for f in fb_def]
    assert [c for c in fb_callees if c.startswith("air.dfdx")], (fb_callees, j_fb)
    assert [c for c in fb_callees if c.startswith("air.sample_texture_2d")], (fb_callees, j_fb)

    rc_f1, j_f1 = _run_shader("frag_1d_clean")
    assert rc_f1 == 0, j_f1
    assert j_f1.get("findings") == [], j_f1

    rc_ff, j_ff = _run_shader("frag_fixed")
    assert rc_ff == 0, j_ff
    assert j_ff.get("findings") == [], j_ff

    rc_fcs, j_fcs = _run_shader("frag_cond_suspect")
    assert rc_fcs == 0, j_fcs
    fcs_def = [f for f in (j_fcs.get("findings") or []) if f.get("tier") == "definite"]
    assert fcs_def == [], f"conditional non-entry block must not emit DEFINITE: {j_fcs}"
    fcs_susp = [
        f for f in (j_fcs.get("findings") or [])
        if f.get("tier") == "suspect" and f.get("kind") == "quad-derivative-divergent"
    ]
    assert fcs_susp, f"expected SUSPECT quad-derivative-divergent: {j_fcs}"

    rc_mo, j_mo = _run_shader("mesh_oob_buggy")
    assert rc_mo == 1, j_mo
    mo_callees = {
        (f.get("details") or {}).get("callee", "")
        for f in (j_mo.get("findings") or [])
        if f.get("tier") == "definite" and f.get("kind") == "mesh-output-oob"
    }
    assert {"air.set_position_mesh", "air.set_primitive_count_mesh"}.issubset(mo_callees), (mo_callees, j_mo)

    rc_mc, j_mc = _run_shader("mesh_cond_clean")
    assert rc_mc == 0, j_mc
    assert j_mc.get("findings") == [], j_mc

    rc_mr1, j_mr1 = _run_shader("mesh_race_buggy", ("--grid", "1,1,1", "--threadgroup", "16,1,1"))
    assert rc_mr1 == 0, j_mr1
    assert j_mr1.get("findings") == [], j_mr1

    rc_mr4, j_mr4 = _run_shader("mesh_race_buggy", ("--grid", "4,1,1", "--threadgroup", "4,1,1"))
    assert rc_mr4 == 1, j_mr4
    mr4_def = [
        f for f in (j_mr4.get("findings") or [])
        if f.get("tier") == "definite" and f.get("kind") == "mesh-prim-count-race"
    ]
    assert len(mr4_def) == 1, j_mr4
    assert (mr4_def[0].get("details") or {}).get("callee") == "air.set_primitive_count_mesh", j_mr4

    rc_mf, j_mf = _run_shader("mesh_fixed", ("--grid", "8,1,1", "--threadgroup", "8,1,1"))
    assert rc_mf == 0, j_mf
    assert j_mf.get("findings") == [], j_mf

    # Round 2 E2E: .metallib render recording with separate vertex + fragment functions must still run
    # QuadUniform on fragment_function; and drawMeshThreads with meshGrid=(1,1,1), meshTpt=(32,1,1)
    # must clamp threadgroup dims so 1-thread mesh launches do not false-positive mesh-prim-count-race.
    air_path = tmp_path / "quad_mesh_v21.air"
    metallib_path = tmp_path / "quad_mesh_v21.metallib"
    rc_air = subprocess.run(
        ["xcrun", "-sdk", "macosx", "metal", "-std=metal3.1", "-c", str(metal), "-o", str(air_path)],
        capture_output=True, text=True, timeout=60,
    )
    assert rc_air.returncode == 0, rc_air.stderr
    rc_lib = subprocess.run(
        ["xcrun", "-sdk", "macosx", "metallib", str(air_path), "-o", str(metallib_path)],
        capture_output=True, text=True, timeout=60,
    )
    assert rc_lib.returncode == 0, rc_lib.stderr

    rec_mlib = tmp_path / "render_mlib.jsonl"
    rec_mlib.write_text(
        json.dumps({
            "seq": 0, "stage": "render", "dispatch_kind": "render",
            "kernel": "vert_pass", "library_path": str(metallib_path),
            "grid": [3, 1, 1], "threads_per_threadgroup": [1, 1, 1],
            "buffers": [],
            "render": {
                "draw_kind": "primitives",
                "fragment_function": {"kernel": "frag_buggy", "library_path": str(metallib_path)},
            },
        }) + "\n" + json.dumps({
            "seq": 1, "stage": "render", "dispatch_kind": "render",
            "kernel": "mesh_race_buggy", "library_path": str(metallib_path),
            "grid": [1, 1, 1], "threads_per_threadgroup": [32, 1, 1],
            "buffers": [],
            "render": {"draw_kind": "mesh_threads"},
        }) + "\n",
        encoding="utf-8",
    )
    r_mlib = _run_cli("analyze", str(rec_mlib), "--no-gpu", "--no-hazard", "--json")
    assert r_mlib.returncode == 1, f"expected rc=1 for metallib frag_buggy:\n{r_mlib.stdout}\n{r_mlib.stderr}"
    j_mlib = json.loads(r_mlib.stdout.strip().splitlines()[-1])
    mlib_defs = [f for f in (j_mlib.get("findings") or []) if f.get("tier") == "definite"]
    assert any(
        f.get("kind") == "quad-derivative-after-discard" and f.get("seq") == 0 for f in mlib_defs
    ), f"expected DEFINITE quad-derivative-after-discard on .metallib fragment shader: {j_mlib}"
    assert not any(
        f.get("kind") == "mesh-prim-count-race" and f.get("seq") == 1 for f in mlib_defs
    ), f"drawMeshThreads (1,1,1) with tpt (32,1,1) must clamp to 1 thread (no race): {j_mlib}"


def test_v21_render_pass_and_raytrace_hazards_buggy_and_fixed(tmp_path: Path) -> None:
    """`airlean analyze --no-gpu --no-sem --allow-empty --json` reports all 7 DEFINITE render-pass
    and raytracing hazard kinds using exact Obj-C interposer event schemas (validated cleanly by
    `airlean rec validate`), and 0 findings on the clean, synchronized counterpart."""
    expected_kinds = {
        "memoryless-load-store",
        "msaa-resolve-conflict",
        "render-feedback-loop",
        "render-compute-barrier",
        "rt-scratch-race",
        "rt-blas-tlas-hazard",
        "rt-ift-slot-oob",
    }

    buggy_rec = tmp_path / "buggy_rp_rt.jsonl"
    buggy_rec.write_text("", encoding="utf-8")
    buggy_events = [
        {"ev": "cb", "n": 1, "cb": 1, "q": 1},
        {"ev": "buffer", "n": 2, "uid": 40, "len": 1024, "hazard": "untracked"},
        {"ev": "buffer", "n": 3, "uid": 500, "len": 4096, "hazard": "untracked"},
        {"ev": "buffer", "n": 4, "uid": 100, "len": 4096, "hazard": "untracked"},
        {
            "ev": "render_pass", "n": 5, "cb": 1, "enc": 1,
            "attachments": [
                {
                    "uid": 10, "slot": "color0", "storage_mode": 3, "load_action": 1,
                    "store_action": 0, "resolve_uid": 0, "sample_count": 1, "level": 0, "slice": 0,
                },
                {
                    "uid": 20, "slot": "color1", "storage_mode": 2, "load_action": 0,
                    "store_action": 2, "resolve_uid": 0, "sample_count": 4, "level": 0, "slice": 0,
                },
                {
                    "uid": 30, "slot": "color2", "storage_mode": 0, "load_action": 0,
                    "store_action": 1, "resolve_uid": 0, "sample_count": 1, "level": 0, "slice": 0,
                },
                {
                    "uid": 40, "slot": "color3", "storage_mode": 0, "load_action": 0,
                    "store_action": 1, "resolve_uid": 0, "sample_count": 1, "level": 0, "slice": 0,
                },
            ],
        },
        {"ev": "render_draw", "n": 6, "cb": 1, "enc": 1, "seq": 1, "kernel": "frag_fb", "read_texs": [30]},
        {"ev": "dispatch", "n": 10, "cb": 1, "enc": 2, "seq": 2, "kernel": "comp_post", "bufs": [["b40", 40]]},
        {
            "ev": "accel_op", "n": 11, "cb": 1, "enc": 3, "op": "build", "accel_uid": 100,
            "src_uid": 0, "scratch_uid": 500, "scratch_off": 0, "scratch_len": 256,
            "ref_uids": [], "accel_untracked": True, "scratch_untracked": True,
        },
        {
            "ev": "accel_op", "n": 12, "cb": 1, "enc": 3, "op": "build", "accel_uid": 101,
            "src_uid": 0, "scratch_uid": 500, "scratch_off": 128, "scratch_len": 256,
            "ref_uids": [], "accel_untracked": True, "scratch_untracked": True,
        },
        {
            "ev": "accel_op", "n": 13, "cb": 1, "enc": 4, "op": "build", "accel_uid": 200,
            "src_uid": 0, "scratch_uid": 0, "scratch_off": 0, "scratch_len": 0,
            "ref_uids": [100], "accel_untracked": True, "scratch_untracked": False,
        },
        {"ev": "ift_create", "n": 14, "uid": 300, "capacity": 4},
        {"ev": "ift_set", "n": 15, "cb": 1, "enc": 5, "seq": 3, "kernel": "rt_trace", "uid": 300, "slot": 4},
        {
            "ev": "dispatch", "n": 16, "cb": 1, "enc": 5, "seq": 3, "kernel": "rt_trace",
            "accel_uids": [100], "untracked_accel_uids": [100],
        },
    ]
    (tmp_path / "buggy_rp_rt.jsonl.events.jsonl").write_text(
        "\n".join(json.dumps(e) for e in buggy_events) + "\n",
        encoding="utf-8",
    )

    rvb = _run_cli("rec", "validate", str(buggy_rec))
    assert rvb.returncode == 0, f"buggy trace failed rec validate:\n{rvb.stdout}\n{rvb.stderr}"
    jvb = json.loads(rvb.stdout.strip().splitlines()[-1])
    assert jvb["valid"] is True and jvb["clean"] is True, jvb
    assert jvb["error_count"] == 0 and jvb["gap_count"] == 0, jvb

    rb = _run_cli("analyze", str(buggy_rec), "--no-gpu", "--no-sem", "--allow-empty", "--json")
    assert rb.returncode == 1, f"expected rc=1 for buggy_rp_rt:\n{rb.stdout}\n{rb.stderr}"
    jb = json.loads(rb.stdout.strip().splitlines()[-1])
    def_findings = [f for f in (jb.get("findings") or []) if f.get("tier") == "definite"]
    def_kinds = {f.get("kind") for f in def_findings}
    assert def_kinds == expected_kinds, (def_kinds ^ expected_kinds, jb)
    blas_hazards = [f for f in def_findings if f.get("kind") == "rt-blas-tlas-hazard"]
    assert len(blas_hazards) >= 2, (blas_hazards, jb)
    blas_msgs = [f.get("message", "") for f in blas_hazards]
    assert any("references accel 100" in m for m in blas_msgs), blas_hazards
    assert any("reads accel 100" in m for m in blas_msgs), blas_hazards

    fixed_rec = tmp_path / "fixed_rp_rt.jsonl"
    fixed_rec.write_text("", encoding="utf-8")
    fixed_events = [
        {"ev": "cb", "n": 1, "cb": 1, "q": 1},
        {"ev": "buffer", "n": 2, "uid": 40, "len": 1024, "hazard": "untracked"},
        {"ev": "buffer", "n": 3, "uid": 41, "len": 1024, "hazard": "untracked"},
        {"ev": "buffer", "n": 4, "uid": 501, "len": 4096, "hazard": "tracked"},
        {"ev": "buffer", "n": 5, "uid": 100, "len": 4096, "hazard": "untracked"},
        {
            "ev": "render_pass", "n": 6, "cb": 1, "enc": 1,
            "attachments": [
                {
                    "uid": 10, "slot": "color0", "storage_mode": 0, "load_action": 1,
                    "store_action": 1, "resolve_uid": 0, "sample_count": 1, "level": 0, "slice": 0,
                },
                {
                    "uid": 20, "slot": "color1", "storage_mode": 2, "load_action": 0,
                    "store_action": 2, "resolve_uid": 21, "sample_count": 4, "level": 0, "slice": 0,
                },
                {
                    "uid": 30, "slot": "color2", "storage_mode": 0, "load_action": 0,
                    "store_action": 1, "resolve_uid": 0, "sample_count": 1, "level": 0, "slice": 0,
                },
                {
                    "uid": 40, "slot": "color3", "storage_mode": 0, "load_action": 0,
                    "store_action": 1, "resolve_uid": 0, "sample_count": 1, "level": 0, "slice": 0,
                },
                {
                    "uid": 35, "slot": "depth", "storage_mode": 2, "load_action": 2,
                    "store_action": 0, "resolve_uid": 0, "sample_count": 1, "level": 0, "slice": 0,
                },
            ],
        },
        # Read-only depth attachment read without barrier -> no render-feedback-loop
        {"ev": "render_draw", "n": 7, "cb": 1, "enc": 1, "seq": 1, "kernel": "frag_depth", "read_texs": [35]},
        # Color attachment read after MTLBarrierScopeRenderTargets (scope=4) -> no render-feedback-loop
        {"ev": "render_barrier", "n": 8, "cb": 1, "enc": 1, "scope": 4, "res": []},
        {"ev": "render_draw", "n": 9, "cb": 1, "enc": 1, "seq": 2, "kernel": "frag_fb", "read_texs": [30]},
        # 2-hop transitive fence (enc 1 -> enc 2 -> enc 3) synchronizing render -> compute
        {"ev": "fence_update", "n": 10, "cb": 1, "enc": 1, "fence": 900},
        {"ev": "fence_wait", "n": 11, "cb": 1, "enc": 2, "fence": 900},
        {"ev": "fence_update", "n": 12, "cb": 1, "enc": 2, "fence": 901},
        {"ev": "fence_wait", "n": 13, "cb": 1, "enc": 3, "fence": 901},
        {"ev": "dispatch", "n": 14, "cb": 1, "enc": 3, "seq": 3, "kernel": "comp_post", "bufs": [["b40", 40]]},
        # Tracked scratch + untracked accel with overlapping scratch ranges -> no rt-scratch-race
        {
            "ev": "accel_op", "n": 15, "cb": 1, "enc": 4, "op": "build", "accel_uid": 100,
            "src_uid": 0, "scratch_uid": 501, "scratch_off": 0, "scratch_len": 256,
            "ref_uids": [], "accel_untracked": True, "scratch_untracked": False,
        },
        {
            "ev": "accel_op", "n": 16, "cb": 1, "enc": 4, "op": "build", "accel_uid": 101,
            "src_uid": 0, "scratch_uid": 501, "scratch_off": 128, "scratch_len": 256,
            "ref_uids": [], "accel_untracked": True, "scratch_untracked": False,
        },
        # 2-hop transitive fence (enc 4 -> enc 5 -> enc 6) synchronizing BLAS -> TLAS -> RT dispatch
        {"ev": "fence_update", "n": 17, "cb": 1, "enc": 4, "fence": 902},
        {"ev": "fence_wait", "n": 18, "cb": 1, "enc": 5, "fence": 902},
        {
            "ev": "accel_op", "n": 19, "cb": 1, "enc": 5, "op": "build", "accel_uid": 200,
            "src_uid": 0, "scratch_uid": 0, "scratch_off": 0, "scratch_len": 0,
            "ref_uids": [100], "accel_untracked": True, "scratch_untracked": False,
        },
        {"ev": "fence_update", "n": 20, "cb": 1, "enc": 5, "fence": 903},
        {"ev": "ift_create", "n": 21, "uid": 300, "capacity": 4},
        {"ev": "fence_wait", "n": 22, "cb": 1, "enc": 6, "fence": 903},
        {"ev": "ift_set", "n": 23, "cb": 1, "enc": 6, "seq": 4, "kernel": "rt_trace", "uid": 300, "slot": 3},
        {
            "ev": "dispatch", "n": 24, "cb": 1, "enc": 6, "seq": 4, "kernel": "rt_trace",
            "accel_uids": [100], "untracked_accel_uids": [100],
        },
        # MTLEvent (signal + wait) synchronizing render -> compute in cb=2
        {"ev": "cb", "n": 25, "cb": 2, "q": 1},
        {
            "ev": "render_pass", "n": 26, "cb": 2, "enc": 10,
            "attachments": [
                {
                    "uid": 41, "slot": "color0", "storage_mode": 0, "load_action": 2,
                    "store_action": 1, "resolve_uid": 0, "sample_count": 1, "level": 0, "slice": 0,
                },
            ],
        },
        {"ev": "signal", "n": 27, "cb": 2, "event": 700, "value": 1},
        {"ev": "wait", "n": 28, "cb": 2, "event": 700, "value": 1},
        {"ev": "dispatch", "n": 29, "cb": 2, "enc": 11, "seq": 5, "kernel": "comp_ev", "bufs": [["b41", 41]]},
        # Round 2 counterexamples: (1) sample_count=4, resolve_uid==uid, store_action=0 (DontCare);
        # (2) disjoint mip view read_tex_ranges (level 1 vs color0 level 0); (3) color_write_mask=0;
        # (4) tracked BLAS (accel_untracked=False) + untracked TLAS (accel_untracked=True).
        {"ev": "cb", "n": 30, "cb": 3, "q": 1},
        {
            "ev": "render_pass", "n": 31, "cb": 3, "enc": 20,
            "attachments": [
                {
                    "uid": 60, "slot": "color0", "storage_mode": 2, "load_action": 2,
                    "store_action": 0, "resolve_uid": 60, "sample_count": 4, "level": 0, "slice": 0,
                },
                {
                    "uid": 61, "slot": "color1", "storage_mode": 0, "load_action": 2,
                    "store_action": 1, "resolve_uid": 0, "sample_count": 1, "level": 0, "slice": 0,
                },
            ],
        },
        {
            "ev": "render_draw", "n": 32, "cb": 3, "enc": 20, "seq": 6, "kernel": "frag_mip",
            "color_write_mask": 2,
            "read_texs": [61],
            "read_tex_ranges": [{"uid": 61, "level_lo": 1, "level_hi": 2, "slice_lo": 0, "slice_hi": 1}],
        },
        {
            "ev": "render_draw", "n": 33, "cb": 3, "enc": 20, "seq": 7, "kernel": "frag_nowrite",
            "color_write_mask": 0,
            "read_texs": [61],
            "read_tex_ranges": [{"uid": 61, "level_lo": 0, "level_hi": 1, "slice_lo": 0, "slice_hi": 1}],
        },
        {
            "ev": "accel_op", "n": 34, "cb": 3, "enc": 21, "op": "build", "accel_uid": 110,
            "src_uid": 0, "scratch_uid": 0, "scratch_off": 0, "scratch_len": 0,
            "ref_uids": [], "accel_untracked": False, "scratch_untracked": False,
        },
        {
            "ev": "accel_op", "n": 35, "cb": 3, "enc": 22, "op": "build", "accel_uid": 210,
            "src_uid": 0, "scratch_uid": 0, "scratch_off": 0, "scratch_len": 0,
            "ref_uids": [110], "accel_untracked": True, "scratch_untracked": False,
        },
    ]
    (tmp_path / "fixed_rp_rt.jsonl.events.jsonl").write_text(
        "\n".join(json.dumps(e) for e in fixed_events) + "\n",
        encoding="utf-8",
    )

    rvf = _run_cli("rec", "validate", str(fixed_rec))
    assert rvf.returncode == 0, f"fixed trace failed rec validate:\n{rvf.stdout}\n{rvf.stderr}"
    jvf = json.loads(rvf.stdout.strip().splitlines()[-1])
    assert jvf["valid"] is True and jvf["clean"] is True, jvf
    assert jvf["error_count"] == 0 and jvf["gap_count"] == 0, jvf

    rf = _run_cli("analyze", str(fixed_rec), "--no-gpu", "--no-sem", "--allow-empty", "--json")
    assert rf.returncode == 0, f"expected rc=0 for fixed_rp_rt:\n{rf.stdout}\n{rf.stderr}"
    jf = json.loads(rf.stdout.strip().splitlines()[-1])
    assert jf.get("findings") == [], jf


def test_v21_homebrew_formula_valid_and_generator(tmp_path: Path) -> None:
    """`Formula/airlean.rb` is valid Ruby with `preserve_rpath`, `caveats`, and a real SHA-256;
    `scripts/release.py homebrew` supports `--version`/`--sha256` and `--wheel`, rejects malformed
    inputs (including trailing newlines); and `airlean.KINDS` includes all 11 v2.1 kinds."""
    v21_kinds = {
        "memoryless-load-store", "msaa-resolve-conflict", "render-feedback-loop",
        "render-compute-barrier", "quad-derivative-after-discard", "quad-derivative-divergent",
        "mesh-output-oob", "mesh-prim-count-race", "rt-blas-tlas-hazard",
        "rt-scratch-race", "rt-ift-slot-oob",
    }
    assert v21_kinds.issubset(airlean.KINDS), v21_kinds - airlean.KINDS

    formula = ROOT / "Formula" / "airlean.rb"
    assert formula.is_file(), f"missing {formula}"
    text = formula.read_text(encoding="utf-8")
    assert "class Airlean < Formula" in text, text
    assert "using: :nounzip" in text, text
    assert "preserve_rpath" in text, text
    assert "def caveats" in text, text
    assert "depends_on arch: :arm64" in text, text
    assert "depends_on macos: :sequoia" in text, text
    assert "doctor" in text, text
    m = re.search(r'^\s*sha256\s+"([0-9a-f]{64})"\s*$', text, re.M)
    assert m is not None, f"expected real 64-hex sha256 in {formula}:\n{text}"
    assert len(set(m.group(1))) > 4, f"placeholder-like sha256 in {formula}: {m.group(1)}"

    r_chk = subprocess.run(["ruby", "-c", str(formula)], capture_output=True, text=True, timeout=30)
    assert r_chk.returncode == 0, f"ruby -c failed on {formula}:\n{r_chk.stdout}\n{r_chk.stderr}"

    test_sha = "0123456789abcdef" * 4
    out_rb = tmp_path / "airlean.rb"
    r_gen = subprocess.run(
        [
            sys.executable, str(ROOT / "scripts" / "release.py"), "homebrew",
            "--version", "2.1.0", "--sha256", test_sha, "-o", str(out_rb),
        ],
        capture_output=True, text=True, timeout=30,
    )
    assert r_gen.returncode == 0, f"release.py homebrew failed:\n{r_gen.stdout}\n{r_gen.stderr}"
    gen_txt = out_rb.read_text(encoding="utf-8")
    assert "v2.1.0/airlean-2.1.0-py3-none-macosx_15_0_arm64.whl" in gen_txt, gen_txt
    assert f'sha256 "{test_sha}"' in gen_txt, gen_txt
    assert "preserve_rpath" in gen_txt, gen_txt
    assert "def caveats" in gen_txt, gen_txt

    r_gen_chk = subprocess.run(["ruby", "-c", str(out_rb)], capture_output=True, text=True, timeout=30)
    assert r_gen_chk.returncode == 0, f"ruby -c failed on generated formula:\n{r_gen_chk.stdout}\n{r_gen_chk.stderr}"

    # Verify `--wheel` version & SHA-256 inference
    dummy_whl = tmp_path / "airlean-2.1.0-py3-none-macosx_15_0_arm64.whl"
    dummy_bytes = b"PK\x05\x06" + b"\x00" * 18
    dummy_whl.write_bytes(dummy_bytes)
    expected_whl_sha = hashlib.sha256(dummy_bytes).hexdigest()
    out_whl_rb = tmp_path / "airlean_whl.rb"
    r_whl = subprocess.run(
        [sys.executable, str(ROOT / "scripts" / "release.py"), "homebrew", "--wheel", str(dummy_whl), "-o", str(out_whl_rb)],
        capture_output=True, text=True, timeout=30,
    )
    assert r_whl.returncode == 0, f"--wheel failed:\n{r_whl.stdout}\n{r_whl.stderr}"
    whl_txt = out_whl_rb.read_text(encoding="utf-8")
    assert f'sha256 "{expected_whl_sha}"' in whl_txt, whl_txt
    assert 'version "2.1.0"' in whl_txt, whl_txt

    # Verify negative rejection (trailing newline & bad SHA)
    for bad_args in (
        ["--version", "2.1.0\n", "--sha256", test_sha],
        ["--version", "2.1.0", "--sha256", "deadbeef"],
    ):
        r_bad = subprocess.run(
            [sys.executable, str(ROOT / "scripts" / "release.py"), "homebrew", *bad_args, "-o", str(tmp_path / "bad.rb")],
            capture_output=True, text=True, timeout=30,
        )
        assert r_bad.returncode == 2, (bad_args, r_bad.returncode, r_bad.stdout, r_bad.stderr)


@pytest.mark.gpu
def test_v21_gpu_interposer_render_accel_ift_recording(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    """Live GPU interposer test: records a Metal binary exercising a render pass (memoryless +
    color attachments, textureBarrier, drawPrimitives, updateFence/waitForFence), a 1-triangle BLAS
    acceleration structure build + updateFence, and an MTLIntersectionFunctionTable (capacity 2,
    slot 0), then verifies real `.events.jsonl` emission, `rec validate`, and clean `analyze`."""
    dylib = recorder.ensure_built()
    monkeypatch.setenv("AIRLEAN_RECORDER_DYLIB", str(dylib))

    src = tmp_path / "metal_v21_probe.mm"
    bin_path = tmp_path / "metal_v21_probe"
    src.write_text(
        "#import <Foundation/Foundation.h>\n"
        "#import <Metal/Metal.h>\n"
        "#include <cstdio>\n"
        "int main() {\n"
        "  @autoreleasepool {\n"
        "    id<MTLDevice> dev = MTLCreateSystemDefaultDevice();\n"
        "    if (!dev) { std::fprintf(stderr, \"no Metal device\\n\"); return 10; }\n"
        "    id<MTLCommandQueue> q = [dev newCommandQueue];\n"
        "    NSString *msl = @\"#include <metal_stdlib>\\n\"\n"
        "      \"using namespace metal;\\n\"\n"
        "      \"vertex float4 v_main(uint vid [[vertex_id]]) {\\n\"\n"
        "      \"  float2 pts[3] = {float2(-0.5f, -0.5f), float2(0.5f, -0.5f), float2(0.0f, 0.5f)};\\n\"\n"
        "      \"  return float4(pts[vid % 3], 0.0f, 1.0f);\\n\"\n"
        "      \"}\\n\"\n"
        "      \"struct FragOut { float4 c0 [[color(0)]]; float4 c1 [[color(1)]]; };\\n\"\n"
        "      \"fragment FragOut f_main() {\\n\"\n"
        "      \"  FragOut o; o.c0 = float4(1, 0, 0, 1); o.c1 = float4(0, 1, 0, 1); return o;\\n\"\n"
        "      \"}\\n\"\n"
        "      \"kernel void k_rt(device uint *out [[buffer(0)]]) { out[0] = 42u; }\\n\";\n"
        "    NSError *err = nil;\n"
        "    id<MTLLibrary> lib = [dev newLibraryWithSource:msl options:nil error:&err];\n"
        "    if (!lib) { std::fprintf(stderr, \"lib err: %s\\n\", err.localizedDescription.UTF8String); return 11; }\n"
        "    id<MTLFunction> vfn = [lib newFunctionWithName:@\"v_main\"];\n"
        "    id<MTLFunction> ffn = [lib newFunctionWithName:@\"f_main\"];\n"
        "    id<MTLFunction> kfn = [lib newFunctionWithName:@\"k_rt\"];\n"
        "    MTLRenderPipelineDescriptor *rpDesc = [MTLRenderPipelineDescriptor new];\n"
        "    rpDesc.vertexFunction = vfn;\n"
        "    rpDesc.fragmentFunction = ffn;\n"
        "    rpDesc.colorAttachments[0].pixelFormat = MTLPixelFormatBGRA8Unorm;\n"
        "    rpDesc.colorAttachments[1].pixelFormat = MTLPixelFormatBGRA8Unorm;\n"
        "    id<MTLRenderPipelineState> rpso = [dev newRenderPipelineStateWithDescriptor:rpDesc error:&err];\n"
        "    if (!rpso) { std::fprintf(stderr, \"rpso err: %s\\n\", err.localizedDescription.UTF8String); return 12; }\n"
        "    id<MTLComputePipelineState> cpso = [dev newComputePipelineStateWithFunction:kfn error:&err];\n"
        "    if (!cpso) { std::fprintf(stderr, \"cpso err: %s\\n\", err.localizedDescription.UTF8String); return 13; }\n"
        "\n"
        "    // 1. Intersection Function Table (capacity = 2, slot 0 populated)\n"
        "    MTLIntersectionFunctionTableDescriptor *iftDesc = [MTLIntersectionFunctionTableDescriptor new];\n"
        "    iftDesc.functionCount = 2;\n"
        "    id<MTLIntersectionFunctionTable> ift = [cpso newIntersectionFunctionTableWithDescriptor:iftDesc];\n"
        "    if (!ift) { std::fprintf(stderr, \"ift nil\\n\"); return 14; }\n"
        "    [ift setOpaqueTriangleIntersectionFunctionWithSignature:MTLIntersectionFunctionSignatureNone atIndex:0];\n"
        "\n"
        "    // 2. 1-triangle BLAS + scratch buffer\n"
        "    float verts[9] = {0.0f, 0.0f, 0.0f, 1.0f, 0.0f, 0.0f, 0.0f, 1.0f, 0.0f};\n"
        "    id<MTLBuffer> vbuf = [dev newBufferWithBytes:verts length:sizeof(verts) options:MTLResourceStorageModeShared];\n"
        "    MTLAccelerationStructureTriangleGeometryDescriptor *geo =\n"
        "        [MTLAccelerationStructureTriangleGeometryDescriptor descriptor];\n"
        "    geo.vertexBuffer = vbuf;\n"
        "    geo.vertexStride = 3 * sizeof(float);\n"
        "    geo.triangleCount = 1;\n"
        "    MTLPrimitiveAccelerationStructureDescriptor *accelDesc =\n"
        "        [MTLPrimitiveAccelerationStructureDescriptor descriptor];\n"
        "    accelDesc.geometryDescriptors = @[geo];\n"
        "    MTLAccelerationStructureSizes sizes = [dev accelerationStructureSizesWithDescriptor:accelDesc];\n"
        "    id<MTLAccelerationStructure> blas = [dev newAccelerationStructureWithSize:sizes.accelerationStructureSize];\n"
        "    NSUInteger scratchBytes = sizes.buildScratchBufferSize > 0 ? sizes.buildScratchBufferSize : 256;\n"
        "    id<MTLBuffer> scratch = [dev newBufferWithLength:scratchBytes options:MTLResourceStorageModePrivate];\n"
        "\n"
        "    // 3. Render pass textures (color + valid memoryless)\n"
        "    MTLTextureDescriptor *cDesc = [MTLTextureDescriptor texture2DDescriptorWithPixelFormat:MTLPixelFormatBGRA8Unorm\n"
        "                                                                                     width:16 height:16 mipmapped:NO];\n"
        "    cDesc.storageMode = MTLStorageModePrivate;\n"
        "    cDesc.usage = MTLTextureUsageRenderTarget;\n"
        "    id<MTLTexture> colorTex = [dev newTextureWithDescriptor:cDesc];\n"
        "    MTLTextureDescriptor *mDesc = [MTLTextureDescriptor texture2DDescriptorWithPixelFormat:MTLPixelFormatBGRA8Unorm\n"
        "                                                                                     width:16 height:16 mipmapped:NO];\n"
        "    mDesc.storageMode = MTLStorageModeMemoryless;\n"
        "    mDesc.usage = MTLTextureUsageRenderTarget;\n"
        "    id<MTLTexture> memlessTex = [dev newTextureWithDescriptor:mDesc];\n"
        "\n"
        "    id<MTLFence> fence1 = [dev newFence];\n"
        "    id<MTLFence> fence2 = [dev newFence];\n"
        "    id<MTLCommandBuffer> cb = [q commandBuffer];\n"
        "\n"
        "    // Encoder A: BLAS build + updateFence\n"
        "    id<MTLAccelerationStructureCommandEncoder> aenc = [cb accelerationStructureCommandEncoder];\n"
        "    [aenc buildAccelerationStructure:blas descriptor:accelDesc scratchBuffer:scratch scratchBufferOffset:0];\n"
        "    [aenc updateFence:fence1];\n"
        "    [aenc endEncoding];\n"
        "\n"
        "    // Encoder B: render pass with memoryless (Clear/DontCare) + color, waitForFence, textureBarrier, draw, updateFence\n"
        "    MTLRenderPassDescriptor *rpd = [MTLRenderPassDescriptor renderPassDescriptor];\n"
        "    rpd.colorAttachments[0].texture = colorTex;\n"
        "    rpd.colorAttachments[0].loadAction = MTLLoadActionClear;\n"
        "    rpd.colorAttachments[0].storeAction = MTLStoreActionStore;\n"
        "    rpd.colorAttachments[1].texture = memlessTex;\n"
        "    rpd.colorAttachments[1].loadAction = MTLLoadActionClear;\n"
        "    rpd.colorAttachments[1].storeAction = MTLStoreActionDontCare;\n"
        "    id<MTLRenderCommandEncoder> renc = [cb renderCommandEncoderWithDescriptor:rpd];\n"
        "    [renc waitForFence:fence1 beforeStages:MTLRenderStageVertex];\n"
        "    [renc setRenderPipelineState:rpso];\n"
        "    [renc textureBarrier];\n"
        "    [renc drawPrimitives:MTLPrimitiveTypeTriangle vertexStart:0 vertexCount:3];\n"
        "    [renc updateFence:fence2 afterStages:MTLRenderStageFragment];\n"
        "    [renc endEncoding];\n"
        "\n"
        "    [cb commit];\n"
        "    [cb waitUntilCompleted];\n"
        "    if (cb.status != MTLCommandBufferStatusCompleted) {\n"
        "      std::fprintf(stderr, \"cb status=%ld err=%s\\n\", (long)cb.status,\n"
        "                   cb.error ? cb.error.localizedDescription.UTF8String : \"none\");\n"
        "      return 15;\n"
        "    }\n"
        "    return 0;\n"
        "  }\n"
        "}\n",
        encoding="utf-8",
    )

    r_cc = subprocess.run(
        [
            "clang++", "-std=c++17", "-fobjc-arc",
            "-framework", "Foundation", "-framework", "Metal",
            str(src), "-o", str(bin_path),
        ],
        capture_output=True, text=True, timeout=60,
    )
    assert r_cc.returncode == 0, f"clang++ failed:\n{r_cc.stdout}\n{r_cc.stderr}"

    rec_path = tmp_path / "v21_live.jsonl"
    r_rec = _run_cli("record", str(rec_path), "--", str(bin_path))
    assert r_rec.returncode == 0, f"airlean record failed:\n{r_rec.stdout}\n{r_rec.stderr}"

    ev_path = tmp_path / "v21_live.jsonl.events.jsonl"
    assert ev_path.is_file(), f"missing {ev_path}"
    events = [json.loads(ln) for ln in ev_path.read_text(encoding="utf-8").splitlines() if ln.strip()]
    by_ev: dict[str, list[dict]] = {}
    for e in events:
        by_ev.setdefault(e.get("ev", ""), []).append(e)

    for required in ("render_pass", "render_draw", "render_barrier", "fence_update", "accel_op", "ift_create", "ift_set"):
        assert by_ev.get(required), f"missing {required!r} in recorded events: {sorted(by_ev)}"

    accel_ops = by_ev["accel_op"]
    assert any(
        "accel_untracked" in a and "scratch_untracked" in a and (a.get("scratch_len") or 0) > 0
        for a in accel_ops
    ), accel_ops
    assert any(i.get("capacity") == 2 for i in by_ev["ift_create"]), by_ev["ift_create"]
    assert any(s.get("slot") == 0 for s in by_ev["ift_set"]), by_ev["ift_set"]

    r_val = _run_cli("rec", "validate", str(rec_path))
    assert r_val.returncode == 0, f"rec validate failed:\n{r_val.stdout}\n{r_val.stderr}"
    j_val = json.loads(r_val.stdout.strip().splitlines()[-1])
    assert j_val["valid"] is True and j_val["clean"] is True, j_val
    assert j_val["error_count"] == 0 and j_val["gap_count"] == 0, j_val

    r_ana = _run_cli("analyze", str(rec_path), "--no-gpu", "--no-sem", "--allow-empty", "--json")
    assert r_ana.returncode == 0, f"airlean analyze failed:\n{r_ana.stdout}\n{r_ana.stderr}"
    j_ana = json.loads(r_ana.stdout.strip().splitlines()[-1])
    assert j_ana.get("findings") == [], j_ana


# --- v2.2.0 E2E & GPU regression tests ---


@pytest.mark.toolchain
def test_v22_standalone_kernel_zero_fp_synthetic_caps(tmp_path: Path) -> None:
    """Standalone `airlean kernel` zero-FP caps:
    (a) omitting `--buffer-sizes` (even with `--grid 16`) caps guessed buffer OOB to SUSPECT (`rc=0`,
        `stage_b: incomplete`);
    (b) zero-filled buffer-loaded index OOB (`s[p.count - 1]`) and buffer-loaded barrier divergence
        (`if (tid == p.sentinel) threadgroup_barrier(...)`) stay tainted to SUSPECT (0 FP) even with
        explicit `--buffer-sizes`;
    (c) explicit `--buffer-sizes` buffer OOB, constant-index stack `alloca` OOB, and unconditional
        threadgroup race remain DEFINITE (`rc=1`); invalid `--buffer-sizes` exits 2."""
    # (a) Guessed buffer size caps OOB to SUSPECT
    oob_m = tmp_path / "buf_oob.metal"
    oob_m.write_text(
        "#include <metal_stdlib>\nusing namespace metal;\n"
        "kernel void buf_oob(device int* out [[buffer(0)]], uint gid [[thread_position_in_grid]]) {\n"
        "  out[gid + 64] = int(gid);\n"
        "}\n",
        encoding="utf-8",
    )
    r_guess = _run_cli(
        "kernel", str(oob_m), "--kernel", "buf_oob", "--grid", "16", "--threadgroup", "16", "--no-gpu", "--json",
    )
    assert r_guess.returncode == 0, f"guessed buffer OOB must cap to SUSPECT (rc=0):\n{r_guess.stdout}\n{r_guess.stderr}"
    j_guess = json.loads(r_guess.stdout.strip().splitlines()[-1])
    assert j_guess["checks"]["stage_b"] == "incomplete", j_guess
    assert j_guess["findings"] and all(f["tier"] == "suspect" for f in j_guess["findings"]), j_guess

    # (b) Zero-filled buffer-loaded index OOB and barrier divergence stay tainted to SUSPECT (0 FP)
    param_oob_m = tmp_path / "param_oob.metal"
    param_oob_m.write_text(
        "#include <metal_stdlib>\nusing namespace metal;\n"
        "struct Params { uint count; uint sentinel; };\n"
        "kernel void param_idx_oob(device const Params& p [[buffer(0)]],\n"
        "                          device int* s [[buffer(1)]],\n"
        "                          uint tid [[thread_position_in_grid]]) {\n"
        "  s[p.count - 1u] = int(tid);\n"
        "}\n"
        "kernel void param_bar_div(device const Params& p [[buffer(0)]],\n"
        "                          device int* out [[buffer(1)]],\n"
        "                          uint tid [[thread_index_in_threadgroup]]) {\n"
        "  threadgroup int smem[64];\n"
        "  smem[tid] = int(tid);\n"
        "  if (tid == p.sentinel) {\n"
        "    threadgroup_barrier(mem_flags::mem_threadgroup);\n"
        "  }\n"
        "  out[tid] = smem[tid];\n"
        "}\n",
        encoding="utf-8",
    )
    r_pidx = _run_cli(
        "kernel", str(param_oob_m), "--kernel", "param_idx_oob", "--grid", "16", "--threadgroup", "16",
        "--buffer-sizes", "16,64", "--no-gpu", "--json",
    )
    assert r_pidx.returncode == 0, f"buffer-loaded index OOB must not be DEFINITE:\n{r_pidx.stdout}\n{r_pidx.stderr}"
    j_pidx = json.loads(r_pidx.stdout.strip().splitlines()[-1])
    assert all(f["tier"] == "suspect" for f in j_pidx["findings"]), j_pidx

    r_pbar = _run_cli(
        "kernel", str(param_oob_m), "--kernel", "param_bar_div", "--grid", "64", "--threadgroup", "64",
        "--buffer-sizes", "16,256", "--no-gpu", "--json",
    )
    assert r_pbar.returncode == 0, f"buffer-loaded barrier divergence must not be DEFINITE:\n{r_pbar.stdout}\n{r_pbar.stderr}"
    j_pbar = json.loads(r_pbar.stdout.strip().splitlines()[-1])
    assert all(f["tier"] == "suspect" for f in j_pbar["findings"]), j_pbar

    # (c) Explicit --buffer-sizes OOB, constant-index stack alloca OOB, and unconditional tg race remain DEFINITE
    r_expl = _run_cli(
        "kernel", str(oob_m), "--kernel", "buf_oob", "--grid", "16", "--threadgroup", "16",
        "--buffer-sizes", "64", "--no-gpu", "--json",
    )
    assert r_expl.returncode == 1, f"explicit --buffer-sizes OOB must be DEFINITE:\n{r_expl.stdout}\n{r_expl.stderr}"
    j_expl = json.loads(r_expl.stdout.strip().splitlines()[-1])
    assert any(f["kind"] == "oob-write" and f["tier"] == "definite" for f in j_expl["findings"]), j_expl

    alloca_m = tmp_path / "alloca_oob.metal"
    alloca_m.write_text(
        "#include <metal_stdlib>\nusing namespace metal;\n"
        "kernel void stack_oob(device int* out [[buffer(0)]], uint gid [[thread_position_in_grid]]) {\n"
        "  int arr[4] = {0, 1, 2, 3};\n"
        "  arr[gid + 8] = int(gid);\n"
        "  out[0] = arr[0];\n"
        "}\n",
        encoding="utf-8",
    )
    r_st = _run_cli(
        "kernel", str(alloca_m), "--kernel", "stack_oob", "--grid", "8", "--threadgroup", "8", "--no-gpu", "--json",
    )
    assert r_st.returncode == 1, f"stack alloca OOB must remain DEFINITE:\n{r_st.stdout}\n{r_st.stderr}"
    j_st = json.loads(r_st.stdout.strip().splitlines()[-1])
    assert any(f["kind"] == "oob-write" and f["tier"] == "definite" for f in j_st["findings"]), j_st

    tg_race_m = tmp_path / "tg_race.metal"
    tg_race_m.write_text(
        "#include <metal_stdlib>\nusing namespace metal;\n"
        "kernel void uncond_race(device int* out [[buffer(0)]], uint tid [[thread_index_in_threadgroup]]) {\n"
        "  threadgroup int smem[64];\n"
        "  smem[tid] = int(tid) + 1;\n"
        "  out[tid] = smem[(tid + 32u) & 63u];\n"
        "}\n",
        encoding="utf-8",
    )
    r_rc = _run_cli(
        "kernel", str(tg_race_m), "--kernel", "uncond_race", "--grid", "64", "--threadgroup", "64", "--no-gpu", "--json",
    )
    assert r_rc.returncode == 1, f"unconditional tg race must remain DEFINITE:\n{r_rc.stdout}\n{r_rc.stderr}"
    j_rc = json.loads(r_rc.stdout.strip().splitlines()[-1])
    assert any(f["kind"] == "race" and f["tier"] == "definite" for f in j_rc["findings"]), j_rc

    # Invalid --buffer-sizes fails closed with exit 2
    for bad_bs in ("0", "bogus", "64,0"):
        r_bad = _run_cli("kernel", str(oob_m), "--buffer-sizes", bad_bs, "--no-gpu")
        assert r_bad.returncode == 2, f"--buffer-sizes {bad_bs!r} must exit 2:\n{r_bad.stdout}\n{r_bad.stderr}"


def test_v22_doctor_and_setup_libmtlrec_consistency() -> None:
    """`airlean --version` reports 2.2.0 and `doctor` + `setup` agree on `libmtlrec.dylib` path."""
    rv = _run_cli("--version")
    assert rv.returncode == 0, rv.stderr
    assert rv.stdout.strip() == "airlean 2.2.0", rv.stdout
    assert airlean.__version__ == "2.2.0"

    r_doc = _run_cli("doctor", "--json")
    j_doc = json.loads(r_doc.stdout.strip().splitlines()[-1])
    r_set = _run_cli("setup")
    assert r_set.stdout.strip(), r_set.stderr
    j_set = json.loads(r_set.stdout.strip().splitlines()[-1])
    doc_dylib = j_doc["checks"]["recorder_dylib"]["path"]
    set_dylib = j_set["recorder_dylib_path"]
    assert doc_dylib == set_dylib, f"doctor ({doc_dylib!r}) != setup ({set_dylib!r})"
    assert Path(doc_dylib).is_file(), f"recorder dylib missing at {doc_dylib!r}"
    assert j_doc["checks"]["recorder_dylib"]["ok"] is True
    assert j_set["recorder_dylib"] is True


@pytest.mark.gpu
@pytest.mark.toolchain
def test_v22_gpu_metal_host_serve_isolation_nondet_and_buffer_kind(tmp_path: Path) -> None:
    """Exercises `airlean-metal-host --serve --shader-validation`:
    - clean -> OOB -> clean has zero stderr bleed across dispatches;
    - `nondet_repeats: 3` on a standalone writable texture resets between repeats (0 FP);
    - `buffer_kind` `"buffer"` vs `"resource"` disambiguates colliding `buffer_id: 0`;
    - explicit indexed render `index_buffer` with `length: 0` fails closed cleanly;
    - EOF shuts down cleanly with 0 orphan `--serve-worker` processes."""
    import base64
    import struct

    host_bin = tmp_path / "airlean-metal-host-v22"
    build = subprocess.run(
        [
            "clang", "-fobjc-arc", "-O2", "-Wall", "-Wextra", "-Werror",
            "-framework", "Foundation", "-framework", "Metal",
            str(ROOT / "lean" / "ffi" / "metal_host.m"), "-o", str(host_bin),
        ],
        cwd=ROOT, capture_output=True, text=True, timeout=120,
    )
    assert build.returncode == 0, f"clang metal_host.m failed:\n{build.stdout}\n{build.stderr}"

    proc = subprocess.Popen(
        [str(host_bin), "--serve", "--shader-validation"],
        stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True,
    )
    assert proc.stdin is not None and proc.stdout is not None

    def _send(req: dict) -> dict:
        proc.stdin.write(json.dumps(req) + "\n")
        proc.stdin.flush()
        line = proc.stdout.readline()
        assert line, "serve exited unexpectedly"
        return json.loads(line)

    try:
        clean_src = (
            "#include <metal_stdlib>\nusing namespace metal;\n"
            "kernel void k_clean(device uint* out [[buffer(0)]], uint gid [[thread_position_in_grid]]) {\n"
            "  out[gid] = gid + 1u;\n"
            "}\n"
        )
        oob_src = (
            "#include <metal_stdlib>\nusing namespace metal;\n"
            "kernel void k_oob(device uint* out [[buffer(0)]], uint gid [[thread_position_in_grid]]) {\n"
            "  out[gid + 4096u] = gid;\n"
            "}\n"
        )
        z16 = base64.b64encode(bytes(16)).decode("ascii")

        # 1. Clean -> OOB -> Clean zero stderr bleed
        r1 = _send({
            "kernel": "k_clean", "source": clean_src, "dispatch_kind": "threads",
            "grid": [4, 1, 1], "threadgroup": [4, 1, 1], "shader_validation": True,
            "buffers": [{"index": 0, "length": 16, "data_b64": z16}],
        })
        assert r1["ok"] is True and r1["shader_validation_stderr"].strip() == "", r1

        r2 = _send({
            "kernel": "k_oob", "source": oob_src, "dispatch_kind": "threads",
            "grid": [4, 1, 1], "threadgroup": [4, 1, 1], "shader_validation": True,
            "buffers": [{"index": 0, "length": 16, "data_b64": z16}],
        })
        sv2 = r2.get("shader_validation_stderr", "")
        assert "Invalid Metal usage" in sv2 and "Invalid store" in sv2, r2

        r3 = _send({
            "kernel": "k_clean", "source": clean_src, "dispatch_kind": "threads",
            "grid": [4, 1, 1], "threadgroup": [4, 1, 1], "shader_validation": True,
            "buffers": [{"index": 0, "length": 16, "data_b64": z16}],
        })
        assert r3["ok"] is True and r3["shader_validation_stderr"].strip() == "", r3

        # 2. `nondet_repeats: 3` standalone writable texture reset (0 FP)
        rw_tex_src = (
            "#include <metal_stdlib>\nusing namespace metal;\n"
            "kernel void k_rw_tex(texture2d<uint, access::read_write> tex [[texture(0)]],\n"
            "                     device uint* out [[buffer(0)]],\n"
            "                     uint2 gid [[thread_position_in_grid]]) {\n"
            "  uint4 v = tex.read(gid);\n"
            "  uint4 nv = uint4(v.x + 1u, 0u, 0u, 1u);\n"
            "  tex.write(nv, gid);\n"
            "  out[gid.x] = nv.x;\n"
            "}\n"
        )
        tex_init = base64.b64encode(struct.pack("<16I", *([7] * 16))).decode("ascii")
        r_nd = _send({
            "kernel": "k_rw_tex", "source": rw_tex_src, "dispatch_kind": "threads",
            "grid": [4, 1, 1], "threadgroup": [4, 1, 1],
            "repeats": 1, "nondet_repeats": 3, "shader_validation": True,
            "buffers": [{"index": 0, "length": 16, "data_b64": z16}],
            "textures": [{
                "id": 0, "index": 0, "type": 2, "pixel_format": 53,
                "width": 4, "height": 4, "depth": 1, "mipmap_levels": 1, "array_length": 1,
                "usage": 3, "resource_usage": 3, "data_b64": tex_init,
            }],
        })
        assert r_nd["ok"] is True, r_nd
        rep_outs = r_nd.get("repeat_outputs") or []
        assert len(rep_outs) == 3, r_nd
        hashes = [ro[0]["sha256"] for ro in rep_outs]
        assert len(set(hashes)) == 1, f"writable texture not reset across nondet_repeats: {hashes}"

        # 3. `buffer_kind` "buffer" vs "resource" with colliding `buffer_id: 0`
        bk_src = (
            "#include <metal_stdlib>\nusing namespace metal;\n"
            "kernel void k_bk(texture2d<uint, access::read> t_buf [[texture(0)]],\n"
            "                 texture2d<uint, access::read> t_res [[texture(1)]],\n"
            "                 device uint* b0 [[buffer(0)]],\n"
            "                 device uint* out [[buffer(1)]],\n"
            "                 uint gid [[thread_position_in_grid]]) {\n"
            "  if (gid == 0u) {\n"
            "    out[0] = t_buf.read(uint2(0, 0)).x;\n"
            "    out[1] = t_res.read(uint2(0, 0)).x;\n"
            "    out[2] = b0[0];\n"
            "  }\n"
            "}\n"
        )
        # 64-byte row alignment covers all Apple Silicon linear texture alignment requirements
        buf_bytes = base64.b64encode(struct.pack("<64I", *([0x11111111] * 64))).decode("ascii")
        res_bytes = base64.b64encode(struct.pack("<64I", *([0x22222222] * 64))).decode("ascii")
        out_dump = tmp_path / "bk_out.bin"
        r_bk = _send({
            "kernel": "k_bk", "source": bk_src, "dispatch_kind": "threads",
            "grid": [1, 1, 1], "threadgroup": [1, 1, 1], "shader_validation": True,
            "buffers": [
                {"index": 0, "length": 256, "data_b64": buf_bytes},
                {"index": 1, "length": 16, "data_b64": z16, "dump_path": str(out_dump)},
            ],
            "resources": [
                {"id": 0, "length": 256, "data_b64": res_bytes, "usage": 1},
            ],
            "textures": [
                {
                    "id": 10, "index": 0, "type": 2, "pixel_format": 53,
                    "width": 1, "height": 1, "depth": 1, "mipmap_levels": 1, "array_length": 1,
                    "usage": 1, "buffer_id": 0, "buffer_kind": "buffer",
                },
                {
                    "id": 11, "index": 1, "type": 2, "pixel_format": 53,
                    "width": 1, "height": 1, "depth": 1, "mipmap_levels": 1, "array_length": 1,
                    "usage": 1, "buffer_id": 0, "buffer_kind": "resource",
                },
            ],
        })
        assert r_bk["ok"] is True, r_bk
        v0, v1, v2, _ = struct.unpack("<4I", out_dump.read_bytes())
        assert (v0, v1, v2) == (0x11111111, 0x22222222, 0x11111111), (hex(v0), hex(v1), hex(v2))

        # 4. Explicit indexed render `index_buffer` with `length: 0` fails closed cleanly
        idx_src = (
            "#include <metal_stdlib>\nusing namespace metal;\n"
            "vertex float4 v_idx(uint vid [[vertex_id]]) { return float4(0, 0, 0, 1); }\n"
            "fragment float4 f_idx() { return float4(1, 0, 0, 1); }\n"
        )
        r_idx0 = _send({
            "kernel": "f_idx", "source": idx_src, "dispatch_kind": "render",
            "grid": [3, 1, 1], "threadgroup": [1, 1, 1], "shader_validation": True,
            "buffers": [],
            "render": {
                "draw_kind": "indexed", "vertex_kernel": "v_idx", "fragment_kernel": "f_idx",
                "primitive_type": 3, "index_count": 3, "index_type": "uint16",
                "index_buffer": {"length": 0, "offset": 0},
                "color_formats": [80], "width": 16, "height": 16,
            },
        })
        assert r_idx0["ok"] is False, r_idx0
    finally:
        proc.stdin.close()
        rc = proc.wait(timeout=15)

    assert rc == 0, f"--serve must exit 0 on EOF, got {rc}"
    pg = subprocess.run(
        ["pgrep", "-f", f"{host_bin}.*--serve-worker"],
        capture_output=True, text=True, timeout=10,
    )
    assert pg.returncode == 1 and pg.stdout.strip() == "", f"orphan serve worker(s): {pg.stdout}"


@pytest.mark.gpu
@pytest.mark.toolchain
def test_v22_gpu_multiop_dispatch_race_buggy_vs_fixed(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    """Multi-op concurrent compute race via `airlean check`:
    - buggy (unsynchronized untracked buffer write->read): DEFINITE `dispatch-race` (`rc=1`) with GPU,
      SUSPECT + `inter_dispatch: incomplete` with `--no-gpu`;
    - fixed (with `memoryBarrierWithScope:MTLBarrierScopeBuffers`): `rc=0`, 0 findings (0 FP)."""
    dylib = recorder.ensure_built()
    monkeypatch.setenv("AIRLEAN_RECORDER_DYLIB", str(dylib))

    src = tmp_path / "v22_race.mm"
    bin_path = tmp_path / "v22_race"
    src.write_text(
        "#import <Foundation/Foundation.h>\n"
        "#import <Metal/Metal.h>\n"
        "#include <cstdio>\n"
        "#include <cstring>\n"
        "int main(int argc, char **argv) {\n"
        "  bool fixed = (argc > 1 && std::strcmp(argv[1], \"fixed\") == 0);\n"
        "  @autoreleasepool {\n"
        "    id<MTLDevice> dev = MTLCreateSystemDefaultDevice();\n"
        "    if (!dev) return 10;\n"
        "    id<MTLCommandQueue> q = [dev newCommandQueue];\n"
        "    NSString *msl = @\"#include <metal_stdlib>\\n\"\n"
        "      \"using namespace metal;\\n\"\n"
        "      \"kernel void k_write(device uint* shared [[buffer(0)]], uint gid [[thread_position_in_grid]]) {\\n\"\n"
        "      \"  shared[gid] = gid + 1u;\\n\"\n"
        "      \"}\\n\"\n"
        "      \"kernel void k_read(device const uint* shared [[buffer(0)]],\\n\"\n"
        "      \"                   device uint* out [[buffer(1)]],\\n\"\n"
        "      \"                   uint gid [[thread_position_in_grid]]) {\\n\"\n"
        "      \"  out[gid] = shared[gid] * 2u;\\n\"\n"
        "      \"}\\n\";\n"
        "    NSError *err = nil;\n"
        "    id<MTLLibrary> lib = [dev newLibraryWithSource:msl options:nil error:&err];\n"
        "    if (!lib) return 11;\n"
        "    id<MTLComputePipelineState> pW = [dev newComputePipelineStateWithFunction:[lib newFunctionWithName:@\"k_write\"] error:&err];\n"
        "    id<MTLComputePipelineState> pR = [dev newComputePipelineStateWithFunction:[lib newFunctionWithName:@\"k_read\"] error:&err];\n"
        "    if (!pW || !pR) return 12;\n"
        "    MTLResourceOptions untracked = MTLResourceStorageModeShared | MTLResourceHazardTrackingModeUntracked;\n"
        "    id<MTLBuffer> shared = [dev newBufferWithLength:64 options:untracked];\n"
        "    id<MTLBuffer> outBuf = [dev newBufferWithLength:64 options:MTLResourceStorageModeShared];\n"
        "    std::memset(shared.contents, 0, 64);\n"
        "    std::memset(outBuf.contents, 0, 64);\n"
        "    id<MTLCommandBuffer> cb = [q commandBuffer];\n"
        "    id<MTLComputeCommandEncoder> enc = [cb computeCommandEncoderWithDispatchType:MTLDispatchTypeConcurrent];\n"
        "    [enc setComputePipelineState:pW];\n"
        "    [enc setBuffer:shared offset:0 atIndex:0];\n"
        "    [enc dispatchThreads:MTLSizeMake(16, 1, 1) threadsPerThreadgroup:MTLSizeMake(16, 1, 1)];\n"
        "    if (fixed) { [enc memoryBarrierWithScope:MTLBarrierScopeBuffers]; }\n"
        "    [enc setComputePipelineState:pR];\n"
        "    [enc setBuffer:shared offset:0 atIndex:0];\n"
        "    [enc setBuffer:outBuf offset:0 atIndex:1];\n"
        "    [enc dispatchThreads:MTLSizeMake(16, 1, 1) threadsPerThreadgroup:MTLSizeMake(16, 1, 1)];\n"
        "    [enc endEncoding];\n"
        "    [cb commit];\n"
        "    [cb waitUntilCompleted];\n"
        "    return cb.status == MTLCommandBufferStatusCompleted ? 0 : 13;\n"
        "  }\n"
        "}\n",
        encoding="utf-8",
    )
    cc = subprocess.run(
        ["clang++", "-std=c++17", "-fobjc-arc", "-framework", "Foundation", "-framework", "Metal",
         str(src), "-o", str(bin_path)],
        capture_output=True, text=True, timeout=60,
    )
    assert cc.returncode == 0, f"clang++ failed:\n{cc.stdout}\n{cc.stderr}"

    r_bug = _run_cli("check", "--json", "--", str(bin_path), "buggy")
    assert r_bug.returncode == 1, f"expected DEFINITE dispatch-race:\n{r_bug.stdout}\n{r_bug.stderr}"
    j_bug = json.loads(r_bug.stdout.strip().splitlines()[-1])
    assert any(
        f["kind"] == "dispatch-race" and f["tier"] == "definite" for f in j_bug["findings"]
    ), j_bug

    r_nogpu = _run_cli("check", "--no-gpu", "--json", "--", str(bin_path), "buggy")
    assert r_nogpu.returncode == 0, f"expected SUSPECT under --no-gpu:\n{r_nogpu.stdout}\n{r_nogpu.stderr}"
    j_nogpu = json.loads(r_nogpu.stdout.strip().splitlines()[-1])
    assert j_nogpu["checks"]["inter_dispatch"] == "incomplete", j_nogpu
    assert any(
        f["kind"] == "dispatch-race" and f["tier"] == "suspect" for f in j_nogpu["findings"]
    ), j_nogpu

    r_fix = _run_cli("check", "--json", "--", str(bin_path), "fixed")
    assert r_fix.returncode == 0, f"fixed barrier binary must be clean:\n{r_fix.stdout}\n{r_fix.stderr}"
    j_fix = json.loads(r_fix.stdout.strip().splitlines()[-1])
    assert j_fix["findings"] == [], j_fix


@pytest.mark.gpu
@pytest.mark.toolchain
def test_v22_gpu_render_fragment_oob_and_tmp_cwd(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    """Live render pass fragment OOB vs clean run from `cwd=/tmp` WITHOUT `--host-bin`:
    - buggy (`fs_oob`) returns `rc=1` with CONFIRMED finding on `fs_oob`;
    - clean (`fs_ok`) returns `rc=0` with 0 findings (0 FP)."""
    dylib = recorder.ensure_built()
    monkeypatch.setenv("AIRLEAN_RECORDER_DYLIB", str(dylib))
    monkeypatch.delenv("AIRLEAN_METAL_HOST", raising=False)

    src = tmp_path / "v22_render_frag.mm"
    bin_path = tmp_path / "v22_render_frag"
    src.write_text(
        "#import <Foundation/Foundation.h>\n"
        "#import <Metal/Metal.h>\n"
        "#include <cstring>\n"
        "int main(int argc, char **argv) {\n"
        "  bool clean = (argc > 1 && std::strcmp(argv[1], \"clean\") == 0);\n"
        "  @autoreleasepool {\n"
        "    id<MTLDevice> dev = MTLCreateSystemDefaultDevice();\n"
        "    if (!dev) return 10;\n"
        "    id<MTLCommandQueue> q = [dev newCommandQueue];\n"
        "    NSString *msl = @\"#include <metal_stdlib>\\n\"\n"
        "      \"using namespace metal;\\n\"\n"
        "      \"vertex float4 vs_full(uint vid [[vertex_id]]) {\\n\"\n"
        "      \"  float2 pts[3] = {float2(-1.0f, -1.0f), float2(3.0f, -1.0f), float2(-1.0f, 3.0f)};\\n\"\n"
        "      \"  return float4(pts[vid % 3], 0.0f, 1.0f);\\n\"\n"
        "      \"}\\n\"\n"
        "      \"fragment float4 fs_oob(device int* out [[buffer(0)]]) {\\n\"\n"
        "      \"  out[4096] = 1;\\n\"\n"
        "      \"  return float4(1, 0, 0, 1);\\n\"\n"
        "      \"}\\n\"\n"
        "      \"fragment float4 fs_ok(device int* out [[buffer(0)]]) {\\n\"\n"
        "      \"  out[0] = 1;\\n\"\n"
        "      \"  return float4(0, 1, 0, 1);\\n\"\n"
        "      \"}\\n\";\n"
        "    NSError *err = nil;\n"
        "    id<MTLLibrary> lib = [dev newLibraryWithSource:msl options:nil error:&err];\n"
        "    if (!lib) return 11;\n"
        "    MTLRenderPipelineDescriptor *rp = [MTLRenderPipelineDescriptor new];\n"
        "    rp.vertexFunction = [lib newFunctionWithName:@\"vs_full\"];\n"
        "    rp.fragmentFunction = [lib newFunctionWithName:(clean ? @\"fs_ok\" : @\"fs_oob\")];\n"
        "    rp.colorAttachments[0].pixelFormat = MTLPixelFormatBGRA8Unorm;\n"
        "    id<MTLRenderPipelineState> pso = [dev newRenderPipelineStateWithDescriptor:rp error:&err];\n"
        "    if (!pso) return 12;\n"
        "    MTLTextureDescriptor *td = [MTLTextureDescriptor texture2DDescriptorWithPixelFormat:MTLPixelFormatBGRA8Unorm\n"
        "                                                                                  width:16 height:16 mipmapped:NO];\n"
        "    td.storageMode = MTLStorageModePrivate;\n"
        "    td.usage = MTLTextureUsageRenderTarget;\n"
        "    id<MTLTexture> colorTex = [dev newTextureWithDescriptor:td];\n"
        "    id<MTLBuffer> fbuf = [dev newBufferWithLength:16 options:MTLResourceStorageModeShared];\n"
        "    std::memset(fbuf.contents, 0, 16);\n"
        "    MTLRenderPassDescriptor *rpd = [MTLRenderPassDescriptor renderPassDescriptor];\n"
        "    rpd.colorAttachments[0].texture = colorTex;\n"
        "    rpd.colorAttachments[0].loadAction = MTLLoadActionClear;\n"
        "    rpd.colorAttachments[0].storeAction = MTLStoreActionStore;\n"
        "    id<MTLCommandBuffer> cb = [q commandBuffer];\n"
        "    id<MTLRenderCommandEncoder> enc = [cb renderCommandEncoderWithDescriptor:rpd];\n"
        "    [enc setRenderPipelineState:pso];\n"
        "    [enc setFragmentBuffer:fbuf offset:0 atIndex:0];\n"
        "    [enc drawPrimitives:MTLPrimitiveTypeTriangle vertexStart:0 vertexCount:3];\n"
        "    [enc endEncoding];\n"
        "    [cb commit];\n"
        "    [cb waitUntilCompleted];\n"
        "    return cb.status == MTLCommandBufferStatusCompleted ? 0 : 13;\n"
        "  }\n"
        "}\n",
        encoding="utf-8",
    )
    cc = subprocess.run(
        ["clang++", "-std=c++17", "-fobjc-arc", "-framework", "Foundation", "-framework", "Metal",
         str(src), "-o", str(bin_path)],
        capture_output=True, text=True, timeout=60,
    )
    assert cc.returncode == 0, f"clang++ failed:\n{cc.stdout}\n{cc.stderr}"

    env = {k: v for k, v in os.environ.items() if k != "AIRLEAN_METAL_HOST"}
    r_bug = subprocess.run(
        [sys.executable, "-m", "airlean", "check", "--json", "--", str(bin_path), "buggy"],
        cwd="/tmp", env=env, capture_output=True, text=True, timeout=180,
    )
    assert r_bug.returncode == 1, f"expected CONFIRMED fs_oob from /tmp:\n{r_bug.stdout}\n{r_bug.stderr}"
    j_bug = json.loads(r_bug.stdout.strip().splitlines()[-1])
    assert any(
        f["tier"] == "confirmed" and f.get("kernel") == "fs_oob" for f in j_bug["findings"]
    ), j_bug

    r_ok = subprocess.run(
        [sys.executable, "-m", "airlean", "check", "--json", "--", str(bin_path), "clean"],
        cwd="/tmp", env=env, capture_output=True, text=True, timeout=180,
    )
    assert r_ok.returncode == 0, f"clean fragment from /tmp must exit 0:\n{r_ok.stdout}\n{r_ok.stderr}"
    j_ok = json.loads(r_ok.stdout.strip().splitlines()[-1])
    assert j_ok["findings"] == [], j_ok


@pytest.mark.gpu
@pytest.mark.toolchain
def test_v22_gpu_dedup_represented_and_strict_complete(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    """Repeated identical clean dispatches use `.represented` dedup (`stage_b: passed`),
    while `--strict-complete` disables dedup (`represented == 0`)."""
    dylib = recorder.ensure_built()
    monkeypatch.setenv("AIRLEAN_RECORDER_DYLIB", str(dylib))

    src = tmp_path / "v22_dedup.mm"
    bin_path = tmp_path / "v22_dedup"
    src.write_text(
        "#import <Foundation/Foundation.h>\n"
        "#import <Metal/Metal.h>\n"
        "#include <cstring>\n"
        "int main() {\n"
        "  @autoreleasepool {\n"
        "    id<MTLDevice> dev = MTLCreateSystemDefaultDevice();\n"
        "    if (!dev) return 10;\n"
        "    id<MTLCommandQueue> q = [dev newCommandQueue];\n"
        "    NSString *msl = @\"#include <metal_stdlib>\\n\"\n"
        "      \"using namespace metal;\\n\"\n"
        "      \"kernel void k_id(device const uint* inp [[buffer(0)]],\\n\"\n"
        "      \"                 device uint* out [[buffer(1)]],\\n\"\n"
        "      \"                 uint gid [[thread_position_in_grid]]) {\\n\"\n"
        "      \"  out[gid] = inp[gid] + gid;\\n\"\n"
        "      \"}\\n\";\n"
        "    NSError *err = nil;\n"
        "    id<MTLLibrary> lib = [dev newLibraryWithSource:msl options:nil error:&err];\n"
        "    if (!lib) return 11;\n"
        "    id<MTLComputePipelineState> pso = [dev newComputePipelineStateWithFunction:[lib newFunctionWithName:@\"k_id\"] error:&err];\n"
        "    if (!pso) return 12;\n"
        "    id<MTLBuffer> inp = [dev newBufferWithLength:64 options:MTLResourceStorageModeShared];\n"
        "    id<MTLBuffer> out = [dev newBufferWithLength:64 options:MTLResourceStorageModeShared];\n"
        "    std::memset(inp.contents, 0, 64);\n"
        "    for (int i = 0; i < 4; ++i) {\n"
        "      std::memset(out.contents, 0, 64);\n"
        "      id<MTLCommandBuffer> cb = [q commandBuffer];\n"
        "      id<MTLComputeCommandEncoder> enc = [cb computeCommandEncoder];\n"
        "      [enc setComputePipelineState:pso];\n"
        "      [enc setBuffer:inp offset:0 atIndex:0];\n"
        "      [enc setBuffer:out offset:0 atIndex:1];\n"
        "      [enc dispatchThreads:MTLSizeMake(16, 1, 1) threadsPerThreadgroup:MTLSizeMake(16, 1, 1)];\n"
        "      [enc endEncoding];\n"
        "      [cb commit];\n"
        "      [cb waitUntilCompleted];\n"
        "    }\n"
        "    return 0;\n"
        "  }\n"
        "}\n",
        encoding="utf-8",
    )
    cc = subprocess.run(
        ["clang++", "-std=c++17", "-fobjc-arc", "-framework", "Foundation", "-framework", "Metal",
         str(src), "-o", str(bin_path)],
        capture_output=True, text=True, timeout=60,
    )
    assert cc.returncode == 0, f"clang++ failed:\n{cc.stdout}\n{cc.stderr}"

    rec_path = tmp_path / "dedup.jsonl"
    r_rec = _run_cli("record", str(rec_path), "--", str(bin_path))
    assert r_rec.returncode == 0, f"record failed:\n{r_rec.stdout}\n{r_rec.stderr}"

    r_dedup = _run_cli("analyze", str(rec_path), "--json")
    assert r_dedup.returncode == 0, f"analyze failed:\n{r_dedup.stdout}\n{r_dedup.stderr}"
    j_dedup = json.loads(r_dedup.stdout.strip().splitlines()[-1])
    assert j_dedup["findings"] == [], j_dedup
    assert j_dedup["checks"]["stage_b"] == "passed", j_dedup
    assert j_dedup["coverage"]["launches"] == 4, j_dedup
    assert j_dedup["coverage"]["represented"] > 0, j_dedup

    r_strict = _run_cli("analyze", str(rec_path), "--strict-complete", "--json")
    assert r_strict.returncode == 0, f"analyze --strict-complete failed:\n{r_strict.stdout}\n{r_strict.stderr}"
    j_strict = json.loads(r_strict.stdout.strip().splitlines()[-1])
    assert j_strict["findings"] == [], j_strict
    assert j_strict["checks"]["stage_b"] == "passed", j_strict
    assert j_strict["coverage"]["represented"] == 0, j_strict
    assert j_strict["coverage"]["full"] == 4, j_strict
