"""`airlean dev hunt`: builds, budget, fix verification, bisection,
version differential, report. GPU-free: fake venvs whose bin/python is a wrapper or a fake worker."""
from __future__ import annotations

import fcntl
import importlib.util
import json
import os
import sys
import time

import pytest

from airlean import cli, paths
from airlean.dev import versions
from airlean.errors import ToolError, UsageError
from airlean.hunt import builds as B
from airlean.hunt import diff as D
from airlean.hunt import report, store
from airlean.hunt import verify as V

HOSTENV = {"macos_build": "27C5", "metal_compiler": "32023.922", "airlean_commit": "abc"}


@pytest.fixture
def hunt(tmp_path, monkeypatch):
    """A private hunt root, results folder, GPU lock and database; no idle waits."""
    monkeypatch.setattr(B, "ROOT", tmp_path / "hunt")
    from airlean.cli import formatting as cli_fmt
    monkeypatch.setattr(cli, "host_environment", lambda: HOSTENV)
    monkeypatch.setattr(cli_fmt, "host_environment", lambda: HOSTENV)
    monkeypatch.setattr(versions, "results", lambda *p: tmp_path.joinpath("results", *p))
    monkeypatch.setattr(store, "results", lambda *p: tmp_path.joinpath("results", *p))
    monkeypatch.setattr(D, "results", lambda *p: tmp_path.joinpath("results", *p))
    monkeypatch.setattr(report, "results", lambda *p: tmp_path.joinpath("results", *p))
    monkeypatch.setenv("AIRLEAN_GPU_LOCK", str(tmp_path / "gpu.lock"))
    monkeypatch.setattr(V, "wait_idle", lambda timeout=0: 0.5)
    monkeypatch.setattr(D, "wait_idle", lambda timeout=0: 0.5)
    return tmp_path


def _script(path, text):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(text)
    path.chmod(0o755)


def fake_build(root, lib, version, python_text=None):
    """A complete build folder: bin/python runs this interpreter with FAKE_LIB=<version> (or is
    `python_text`), one distribution, a manifest."""
    bid = f"{lib}-{version}"
    v = root / bid
    _script(v / "bin" / "python", python_text or f'#!/bin/sh\nFAKE_LIB={version} exec "{sys.executable}" "$@"\n')
    d = v / "lib" / "python3.12" / "site-packages" / f"{lib}-{version}.dist-info"
    d.mkdir(parents=True)
    (d / "RECORD").write_text(f"{lib}/__init__.py,sha256=x,1\n")
    m = {"id": bid, "lib": lib, "version": version, "commit": "", "channel": "release", "records": B.records(v),
         "metallibs": {}, "created": "2026-12-13T00:00:00"}
    (v / "manifest.json").write_text(json.dumps(m))
    return m


def test_main_checkout_of_a_worktree(tmp_path):
    main, wt = tmp_path / "main", tmp_path / "wt"
    (main / ".git" / "worktrees" / "w").mkdir(parents=True)
    (main / ".git" / "worktrees" / "w" / "commondir").write_text("../..\n")
    wt.mkdir()
    (wt / ".git").write_text(f"gitdir: {main}/.git/worktrees/w\n")
    assert paths._main_checkout(wt) == main.resolve()
    assert paths._main_checkout(main) == main          # .git is a folder: not a worktree


def test_resolve_and_requirements(monkeypatch):
    monkeypatch.setattr(B, "latest_release", lambda lib: "0.33.0")
    assert B.resolve("mlx", "latest") == ("release", "0.33.0")
    assert B.resolve("mlx", "0.32.5") == ("release", "0.32.5")
    assert B.resolve("mlx", "b38ebf4") == ("commit", "b38ebf4")
    assert B.resolve("torch", "2.17.0.dev20261209") == ("nightly", "2.17.0.dev20261209")
    assert B.requirements("mlx", "release", "0.32.5") == ["mlx==0.32.5", "numpy"]
    assert "mlx @ git+https://github.com/ml-explore/mlx@b38ebf4" in B.requirements("mlx", "commit", "b38ebf4")
    with pytest.raises(ToolError):
        B.requirements("torch", "commit", "abcdef1")
    with pytest.raises(ToolError):
        B.nightly_versions("mlx")
    with pytest.raises(UsageError):
        B.resolve("tf", "0.32.5")
    with pytest.raises(UsageError):
        B.resolve("mlx", "not-a-version")



def test_version_key_puts_dev_builds_before_their_release():
    """PEP 440: 2.15.0.dev20250101 (a nightly) comes before 2.15.0; the hunt picks the build
    before a new one and the 'fixed?' suggestion by this order."""
    order = ["2.14.1", "2.15.0.dev20250101", "2.15.0.dev20250102", "2.15.0", "2.15.1", "2.16.0.dev20250301"]
    assert sorted(reversed(order), key=B.version_key) == order
    assert B.version_key("0.32.5+g1a2b3c4") == B.version_key("0.32.5")

FAKE_UV = """#!/bin/sh
echo "$* | cache=$UV_CACHE_DIR" >> "{log}"
case "$1" in
venv) mkdir -p "$5/bin"; cp "{probe}" "$5/bin/python" ;;
pip)  d=$(dirname $(dirname "$5"))/lib/python3.12/site-packages/mlx-9.9.9.dist-info
      mkdir -p "$d"; echo "mlx/core.so,sha256=y,9" > "$d/RECORD" ;;
esac
"""


def test_fetch_is_immutable_with_a_private_cache(hunt, monkeypatch):
    log, probe = hunt / "uv.log", hunt / "probe"
    _script(probe, "#!/bin/sh\necho '%s'\n" % json.dumps({"version": "9.9.9", "commit": "", "python": "3.12.7",
                                                          "metallibs": {"lib/mlx.metallib": "ab"}}))
    _script(hunt / "bin" / "uv", FAKE_UV.format(log=log, probe=probe))
    monkeypatch.setattr(B.shutil, "which", lambda name: str(hunt / "bin" / "uv"))
    b, new = B.fetch("mlx", "9.9.9")
    assert new and b["id"] == "mlx-9.9.9" and b["metallibs"] == {"lib/mlx.metallib": "ab"}
    assert b["records"] == {"mlx-9.9.9.dist-info": B.records(B.venv(b))["mlx-9.9.9.dist-info"]}
    assert b["macos_build"] == "27C5" and B.intact(b)
    calls = log.read_text().splitlines()
    assert all(f"cache={B.ROOT / '.uv-cache'}" in c for c in calls)
    assert sum(c.startswith("pip install") for c in calls) == 1 and calls[-1].startswith("cache clean")
    again, new = B.fetch("mlx", "9.9.9")
    assert not new and again["id"] == b["id"]
    assert len(log.read_text().splitlines()) == len(calls)      # nothing installed into the build again
    assert not list(B.ROOT.glob(".partial-*"))
    (B.venv(b) / "lib" / "python3.12" / "site-packages" / "mlx-9.9.9.dist-info" / "RECORD").write_text("changed")
    assert not B.intact(b)


def test_budget_evicts_least_recently_used(hunt, monkeypatch):
    sizes = {}
    for i, v in enumerate(("1.0", "1.1", "1.2")):
        b = fake_build(B.ROOT, "mlx", v)
        (B.venv(b) / "blob").write_bytes(os.urandom(1 << 20))
        t = time.time() - 7200 + i * 60           # 1.0 least recently used
        os.utime(B.venv(b) / "manifest.json", (t, t))
        sizes[v] = B.disk_usage(B.venv(b))
    monkeypatch.setenv(B.BUDGET_ENV, str((sizes["1.1"] + sizes["1.2"] + 4096) / 2 ** 30))
    assert B.enforce_budget(keep={"mlx-1.2"}) == ["mlx-1.0"]
    assert [b["id"] for b in B.builds()] == ["mlx-1.1", "mlx-1.2"]
    monkeypatch.setenv(B.BUDGET_ENV, str(sizes["1.2"] / 2 ** 31))      # not even one build fits
    B.touch(B.find("mlx-1.1"))                                         # used just now: protected
    with pytest.raises(ToolError, match="over the budget"):
        B.enforce_budget(keep={"mlx-1.2"})
    assert len(B.builds()) == 2


REPRO = """import os, pathlib, sys
n = pathlib.Path(sys.argv[0]).with_name("runs")
k = int(n.read_text()) + 1 if n.exists() else 1
n.write_text(str(k))
v = os.environ.get("FAKE_LIB")
if v == "1.1" and k == 2:
    print("[METAL] Command buffer execution failed: Caused GPU Timeout Error (kIOGPUCommandBufferCallbackErrorTimeout)")
    sys.exit(1)
print("observed: wrong" if v == "1.0" else "observed: right")
sys.exit(1 if v == "1.0" else 0)
"""


def _ledger(tmp_path, monkeypatch):
    root = tmp_path / "repo"
    _script(root / "triage" / "z1-fake" / "repro.py", REPRO)
    (root / "BUGS.md").write_text(
        "## A. Open\n\n| # | Library (versions checked) | What |\n|---|---|---|\n"
        "| Z1 | MLX 1.0 | wrong ([triage](triage/z1-fake/)) |\n| Z2 | MLX 1.0 | no repro |\n"
        "| Z3 | PyTorch 2.15 | other library |\n")
    monkeypatch.setattr(versions, "REPO", root)
    monkeypatch.setenv("AIRLEAN_BUGS_REPO", str(root / "triage"))
    monkeypatch.setattr(versions, "bug_rows", lambda path=root / "BUGS.md", f=versions.bug_rows: f(path))


def test_verify_repeats_environmental_runs_and_suggests_fixes(hunt, monkeypatch, capsys):
    _ledger(hunt, monkeypatch)
    for v in ("1.0", "1.1", "1.2"):
        fake_build(B.ROOT, "mlx", v)
    assert V.verify("mlx") == 0
    out = capsys.readouterr().out
    z1 = next(line for line in out.splitlines() if line.startswith("Z1"))
    assert z1.split()[1] == "reproduced" and "fixed? not reproduced on mlx-1.1 and mlx-1.2" in z1
    assert "no repro.py" in next(line for line in out.splitlines() if line.startswith("Z2"))
    assert "Z3" not in out
    con = store.connect()
    rows = {o["build"]: o for o in store.latest(con, "verify") if o["subject"] == "Z1"}
    assert rows["mlx-1.1"]["status"] == "not reproduced"            # the GPU timeout run was repeated
    assert "repeated on an idle machine; first run: reproduced" in rows["mlx-1.1"]["detail"]
    saved = json.loads((hunt / "results" / "versions" / "z1-fake.json").read_text())
    assert len(saved) == 3                                           # `airlean facts` sees the runs
    html = (hunt / "results" / "hunt" / "index.html")
    assert report.write() == str(html)
    text = html.read_text()
    assert "mlx-1.2" in text and 'class="reproduced"' in text and "Private" in text


def test_environmental_run_without_an_idle_machine_does_not_count(hunt, monkeypatch, tmp_path):
    monkeypatch.setattr(V, "wait_idle", lambda timeout=0: None)
    repro = tmp_path / "r" / "repro.py"
    _script(repro, "print('out of memory'); raise SystemExit(1)\n")
    b = fake_build(B.ROOT, "mlx", "1.0")
    r = V.counted_run(repro, B.venv(b), 60, 0)
    assert r["result"].startswith("not repeated") and r["result"] != "reproduced"


def test_bisect_skips_builds_that_cannot_run(hunt, monkeypatch, tmp_path, capsys):
    vs = [f"2.17.0.dev2026120{i}" for i in range(1, 8)]
    made = {v: fake_build(B.ROOT, "torch", v) for v in vs}
    monkeypatch.setattr(B, "nightly_versions", lambda lib: vs)
    monkeypatch.setattr(B, "fetch", lambda lib, v, keep=(): (made[v], False))
    repro = tmp_path / "r" / "repro.py"
    _script(repro, "import os, sys\nd = int(os.environ['FAKE_LIB'][-1])\n"
                   "sys.exit(2 if d == 5 else 1 if d >= 5 else 0)\n")
    assert V.bisect(str(repro), "torch", vs[0], vs[-1]) == 0
    out = capsys.readouterr().out
    assert f"last build like {vs[0]}: {vs[3]}" in out and f"first build like {vs[-1]}: {vs[5]}" in out
    assert f"cannot tell: {vs[4]}" in out


def test_classify_changes():
    ok, bad = {"kind": ""}, {"kind": "value"}
    internal = {"error": "RuntimeError: unable to load kernel", "cls": "internal"}
    assert D.classify(ok, internal) == D.LOAD_FAILURE
    assert D.classify(ok, bad) == D.VALUE_REGRESSION
    assert D.classify(bad, ok) == D.IMPROVED
    assert D.classify(ok, {"error": "died (exit -11)", "cls": "died"}) == D.CHANGED
    assert D.classify({"cls": "tool", "error": "missing"}, {"error": "died (exit -11)", "cls": "died"}) == D.CHANGED
    assert D.classify(ok, ok) is None
    assert D.classify(ok, {"cls": "tool", "error": "KeyError"}) is None       # no case: nothing to compare


FAKE_WORKER = """#!{py}
import json, os, pathlib, signal, sys
spec, out = sys.argv[4], sys.argv[5]
fail = {fail!r}
done = {{json.loads(x)["key"] for x in open(out)}} if os.path.exists(out) else set()
for op, seed, oracle in json.load(open(spec))["cases"]:
    key = f"{{op}}:{{seed}}:{{oracle}}"
    if key in done:
        continue
    pathlib.Path(out + ".current").write_text(json.dumps([op, seed, oracle]))
    if fail.get(op) == "die":
        os.kill(os.getpid(), signal.SIGSEGV)
    rec = {{"key": key, "op": op, "seed": seed, "oracle": oracle, "dtype": "float32", "kind": "", "cls": "",
           "error": None}}
    if fail.get(op) == "internal":
        rec.update(error="RuntimeError: unable to load kernel x", cls="internal")
    if fail.get(op) == "value":
        rec["kind"] = "value"
    open(out, "a").write(json.dumps(rec) + "\\n")
"""


def test_diff_reports_load_failures_regressions_and_deaths(hunt, monkeypatch, capsys):
    old = fake_build(B.ROOT, "mlx", "1.0", FAKE_WORKER.format(py=sys.executable, fail={"d": "value"}))
    new = fake_build(B.ROOT, "mlx", "1.1", FAKE_WORKER.format(py=sys.executable,
                                                              fail={"b": "die", "c": "internal", "e": "value"}))
    cases = [[op, 0, "diff"] for op in "abcde"]
    monkeypatch.setattr(D, "corpus", lambda *a, **k: cases)
    assert D.diff(old["id"], new["id"], case_timeout=60) == 0
    rep = json.loads((hunt / "results" / "hunt" / "diff-mlx-1.0-mlx-1.1.json").read_text())
    ch = rep["changes"]
    assert set(ch) == {"b:0:diff", "c:0:diff", "d:0:diff", "e:0:diff"}
    assert ch["c:0:diff"]["kind"] == D.LOAD_FAILURE and ch["e:0:diff"]["kind"] == D.VALUE_REGRESSION
    assert ch["c:0:diff"]["errors"] == ["", "RuntimeError: unable to load kernel x"]
    assert ch["d:0:diff"]["kind"] == D.IMPROVED
    assert ch["b:0:diff"]["kind"] == D.CHANGED and ch["b:0:diff"]["new"].startswith("died")
    assert ch["b:0:diff"]["note"] == "repeated on an idle machine"
    assert not (hunt / "results" / "hunt" / "diff-mlx-1.0-mlx-1.1").exists()      # worker files deleted
    obs = store.connect().execute("SELECT subject, status FROM observations").fetchall()
    assert ("mlx:c:0:diff", D.LOAD_FAILURE) in [tuple(o) for o in obs]
    assert "a lead for triage, not a finding" in capsys.readouterr().out


def test_fingerprints_ignore_lines_paths_and_jit_hashes():
    a = {"kind": "oob-read", "kernel": "Abs_float32_3f9a1c2b7d", "line": 120, "src": "/x/a/unary.h:40",
         "details": {"code": "lib:/venv1/mlx.metallib"}}
    b = dict(a, kernel="Abs_float32_77e0aa11bb", line=480, src="/y/b/unary.h:40",
             details={"code": "lib:/venv2/mlx.metallib"})
    assert store.finding_fingerprints("mlx", a) == store.finding_fingerprints("mlx", b)
    assert store.finding_fingerprints("mlx", dict(a, src="/x/a/unary.h:41"))[0] != store.finding_fingerprints("mlx", a)[0]
    assert store.kernel_family("gemv_float16_bm8_bn32") == store.kernel_family("gemv_bfloat16_bm4_bn16")
    assert store.fuzz_fingerprint("mlx", {"op": "sum", "dtype": "f", "kind": ""}) == ""
    assert store.fuzz_fingerprint("mlx", {"op": "sum", "dtype": "f", "kind": "value"}) != store.fuzz_fingerprint(
        "mlx", {"op": "sum", "dtype": "f", "kind": "special"})


def test_gpu_lock_is_exclusive_and_reentrant(hunt):
    from airlean.hunt import gpu_lock, lock_path
    with gpu_lock():
        with gpu_lock():
            with open(lock_path(), "a") as f, pytest.raises(BlockingIOError):
                fcntl.flock(f, fcntl.LOCK_EX | fcntl.LOCK_NB)
    with open(lock_path(), "a") as f:
        fcntl.flock(f, fcntl.LOCK_EX | fcntl.LOCK_NB)        # released


def test_fuzz_versions_needs_exit_status_and_line():
    spec = importlib.util.spec_from_file_location("fuzz_versions", paths.REPO / "scripts" / "fuzz_versions.py")
    fv = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(fv)
    assert fv.result({"exit": 1, "output": ["x", "REPRODUCED"], "result": "reproduced"}) == "reproduced"
    assert fv.result({"exit": 0, "output": ["NOT REPRODUCED"], "result": "not reproduced"}) == "not reproduced"
    assert fv.result({"exit": 1, "output": ["Traceback", "ImportError: x"], "result": "reproduced"}).startswith("error")


def test_run_verifies_and_diffs_each_new_build_once(hunt, monkeypatch, capsys):
    from airlean.hunt import schedule
    fake_build(B.ROOT, "mlx", "1.0")
    new = fake_build(B.ROOT, "mlx", "1.1")
    monkeypatch.setattr(B, "fetch", lambda lib, spec: (new, False))
    calls = []

    def fake(kind):
        def f(*args, db=None, **kw):
            calls.append((kind, args[-1] if kind == "diff" else args[1]))
            store.start_run(store.connect(db), kind, {"args": args})
            return 0
        return f
    monkeypatch.setattr(schedule, "verify", fake("verify"))
    monkeypatch.setattr(schedule, "diff", fake("diff"))
    assert schedule.run(["mlx"], hours=-1) == 0                # past the time box: nothing starts
    assert calls == [] and "skipped (past --hours): verify mlx-1.1, diff mlx-1.0 mlx-1.1" in capsys.readouterr().out
    assert schedule.run(["mlx"]) == 0
    assert calls == [("verify", ["mlx-1.0", "mlx-1.1"]), ("diff", "mlx-1.1")]
    assert schedule.run(["mlx"]) == 0 and len(calls) == 2       # seen: not again
