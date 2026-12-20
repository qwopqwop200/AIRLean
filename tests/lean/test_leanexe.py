"""airlean.lean.exe: where the Lean executables are, whether they are current (by content, lake's
traces), that a missing one stops the run (no Python fallback), and the persistent batch process. GPU-free; the
fake executables are small Python scripts, the fake `lake` a shell script."""
import importlib.util
import os
import shutil
import subprocess
import sys

import pytest

from airlean.dispatch import DEFINITE, Finding
from airlean.engine import findings
from airlean.errors import ToolError
from airlean.hazard import apicheck
from airlean.lean import covcheck, verdict
from airlean.lean import exe as leanexe
from airlean.paths import REPO
from airlean.tools import doctor


@pytest.fixture
def tree(tmp_path, monkeypatch):
    """A lean/ folder with one built executable `x`, and a `lake` whose --no-build says "stale"
    while lean/STALE exists; lake.log has one line per lake call."""
    lean = tmp_path / "lean"
    (lean / "A").mkdir(parents=True)
    (lean / "A" / "B.lean").write_text("def b := 1\n")
    (lean / "X.lean").write_text("import A.B\n")
    (lean / "lakefile.toml").write_text('name = "t"\n')
    bin_ = lean / ".lake" / "build" / "bin"
    bin_.mkdir(parents=True)
    (bin_ / "x").write_text("exe")
    lake = tmp_path / "lake"
    lake.write_text(f'#!/bin/sh\necho "$@" >> {tmp_path}/lake.log\n[ -e STALE ] && exit 3\nexit 0\n')
    lake.chmod(0o755)
    monkeypatch.setattr(leanexe, "LEAN", lean)
    monkeypatch.setattr(leanexe, "BIN", bin_)
    monkeypatch.setattr(leanexe, "lake", lambda: str(lake))
    new_process(monkeypatch)
    return lean


def new_process(monkeypatch):
    """Forget what this process learnt about the sources and the executables."""
    monkeypatch.setattr(leanexe, "_hashes", {})
    monkeypatch.setattr(leanexe, "_said", {})


def _calls(lean) -> int:
    log = lean.parent / "lake.log"
    return len(log.read_text().splitlines()) if log.exists() else 0


def test_stale_by_content_through_lake(tree, monkeypatch):
    assert leanexe.stale("y") == "no y"
    assert leanexe.stale("x") == "" and _calls(tree) == 1
    assert (tree.parent / "lake.log").read_text() == "build --no-build x\n"
    # lake's yes is kept next to the executable: a later process asks no lake while the
    # sources are the same; a touch is no change
    new_process(monkeypatch)
    os.utime(tree / "A" / "B.lean")
    assert leanexe.stale("x") == "" and _calls(tree) == 1
    # an edit of an imported file: lake is asked again, and says stale (once per process)
    (tree / "STALE").touch()
    (tree / "A" / "B.lean").write_text("def b := 2\n")
    new_process(monkeypatch)
    assert leanexe.stale("x") == "x is stale" and _calls(tree) == 2
    assert leanexe.stale("x") == "x is stale" and _calls(tree) == 2
    # rebuilt: lake says current again, a new stamp
    (tree / "STALE").unlink()
    (leanexe.BIN / "x").write_text("exe2")
    assert leanexe.stale("x") == "" and _calls(tree) == 3
    monkeypatch.setattr(leanexe, "lake", lambda: None)
    new_process(monkeypatch)
    assert leanexe.stale("x") == ""                 # the stamp holds without lake
    (tree / "lakefile.toml").write_text('name = "u"\n')
    new_process(monkeypatch)
    assert leanexe.stale("x") == "x not checked against its sources (no `lake`)"


def test_require(tree):
    assert leanexe.require("x", "this") == leanexe.BIN / "x"
    with pytest.raises(ToolError, match="fuzz needs `lake exe y`: no y .run `airlean setup --lean`"):
        leanexe.require("y", "fuzz")


def test_no_python_fallback(tree, monkeypatch):
    """Without its executable a decider stops the run (ToolError, exit 4): no Python rules
    decide instead."""
    monkeypatch.setattr(leanexe, "BIN", tree / "missing")
    f = Finding(kind="race", tier=DEFINITE, kernel="k", message="m")
    for call in (lambda: verdict.ask([{"op": "tables"}]), lambda: findings.guard_tiers([f]),
                 lambda: covcheck.run_claims(True, [], None, [], [], [], "r.jsonl")):
        with pytest.raises(ToolError, match="run `airlean setup --lean`"):
            call()


def test_doctor_names_who_decides(tree, monkeypatch):
    monkeypatch.setattr(leanexe, "EXES", {"x": "this", "y": "that"})
    head, y = doctor.lean()
    assert head.lines() == [
        f"ok    Lean deciders: 1 of 2 built and current (sources sha256:{leanexe.sources_hash()[:12]}) (x)"
    ]
    assert y.status == doctor.FAIL and y.lines() == [
        "fail  Lean decider y: no y: runs that need it (that) stop with exit 4",
        "      fix: run `airlean setup --lean`"]


ECHO = """import sys
open({starts!r}, "a").write("start\\n")
for line in sys.stdin:
    line = line.rstrip("\\n")
    if line == "die":
        sys.exit(3)
    if line == "two":
        print("a"); print("b"); sys.stdout.flush(); continue
    if line == "wait":
        sys.stdin.readline()
    if line.startswith("goal") or not line.startswith("+"):
        print("ok " + line, flush=True)
"""


@pytest.fixture
def echo(tmp_path, monkeypatch):
    """An executable that answers each line (a line starting with + continues a request) with
    `ok LINE`; STARTS gets one line per process start."""
    exe = tmp_path / "echo"
    (tmp_path / "echo.py").write_text(ECHO.format(starts=str(tmp_path / "starts")))
    exe.write_text(f"#!/bin/sh\nexec {sys.executable} {tmp_path / 'echo.py'}\n")
    exe.chmod(0o755)
    yield exe
    leanexe.stop_all()


def _starts(exe) -> int:
    return len((exe.parent / "starts").read_text().splitlines())


def test_one_process_for_many_requests(echo):
    assert leanexe.run(echo, ["a", "b"]) == ["ok a", "ok b"]
    assert leanexe.run(echo, ["+x\n+y\ngoal 1"]) == ["ok goal 1"]     # one request of 3 lines
    many = [f"{i:06d}" * 20 for i in range(20_000)]                   # 2.4 MB each way: no deadlock
    assert leanexe.run(echo, many) == ["ok " + x for x in many]
    assert _starts(echo) == 1
    assert leanexe.run(echo, ["c"], args=("--other",)) == ["ok c"] and _starts(echo) == 2


def test_failures_stop_the_process(echo):
    with pytest.raises(leanexe.LeanError, match="echo: exit 3"):
        leanexe.run(echo, ["a", "die", "b"])
    assert leanexe.run(echo, ["a"]) == ["ok a"] and _starts(echo) == 2  # a new one
    with pytest.raises(leanexe.LeanError, match="2 answer lines to 1 requests"):
        leanexe.run(echo, ["two"])
    with pytest.raises(leanexe.LeanError, match="no answer in 1 s"):
        leanexe.run(echo, ["wait"], timeout=1)
    assert leanexe.run(echo, ["a"]) == ["ok a"] and _starts(echo) == 4


@pytest.mark.lean
def test_an_edit_of_an_imported_module_makes_the_executable_stale(tmp_path, monkeypatch):
    """An executable older than a Lean file it imports through another module is stale, and the
    deciders do not use it (the lead's case: an apicheck built before ApiRules.lean changed
    decided with the old rules): it stops the run; a touch is no change. A tiny lake project built here."""
    proj = tmp_path / "p"
    (proj / "Lib").mkdir(parents=True)
    shutil.copy(leanexe.LEAN / "lean-toolchain", proj)
    (proj / "lakefile.toml").write_text('name = "p"\n\n[[lean_lib]]\nname = "Lib"\n\n'
                                        '[[lean_exe]]\nname = "m"\nroot = "Main"\n')
    (proj / "Lib" / "A.lean").write_text("def a : Nat := 1\n")
    (proj / "Lib.lean").write_text("import Lib.A\n")
    (proj / "Main.lean").write_text("import Lib\ndef main : IO Unit := IO.println s!\"{a}\"\n")
    r = subprocess.run([leanexe.lake(), "build", "m"], cwd=proj, capture_output=True, text=True,
                       timeout=600)
    assert r.returncode == 0, r.stdout + r.stderr
    monkeypatch.setattr(leanexe, "LEAN", proj)
    monkeypatch.setattr(leanexe, "BIN", proj / ".lake" / "build" / "bin")
    new_process(monkeypatch)
    assert leanexe.stale("m") == ""
    os.utime(proj / "Lib" / "A.lean")
    new_process(monkeypatch)
    assert leanexe.stale("m") == ""
    (proj / "Lib" / "A.lean").write_text("def a : Nat := 2\n")
    new_process(monkeypatch)
    assert leanexe.stale("m") == "m is stale"
    with pytest.raises(ToolError, match="m is stale"):
        leanexe.require("m", "the test")


def test_a_stale_apicheck_stops_the_run(monkeypatch):
    monkeypatch.setattr(leanexe, "stale", lambda name: f"{name} is stale")
    with pytest.raises(ToolError, match="apicheck is stale .run `airlean setup --lean`"):
        apicheck.decide([dict(cbs=[], releases=[], validation=[])])


def test_a_stale_executable_stops_the_run(monkeypatch):
    monkeypatch.setattr(leanexe, "stale", lambda name: f"{name} is stale")
    with pytest.raises(ToolError, match="verdictcheck is stale"):
        verdict.ask([{"op": "tables"}])


def test_lake_build_builds_every_executable():
    """`lake build` (lean.yml, ci.yml) compiles the proofs and the production multicall executable."""
    import tomllib
    lakefile = tomllib.loads((REPO / "lean" / "lakefile.toml").read_text())
    assert set(lakefile["defaultTargets"]) == {"AIRLean", leanexe.PROD_BIN}


def test_a_wheel_runs_the_executables_built_from_its_sources(tree, tmp_path, monkeypatch):
    """scripts/build_wheel.py bundles the executables, relinked against the toolchain's shared
    library, with the Lean sources; an installed wheel (no checkout) takes one as current only
    when its stamp holds the hash of the installed sources, its size and the library's. It never
    asks lake; stale is exit 4. (The relink itself: a fake here, the real one in release.yml.)"""
    spec = importlib.util.spec_from_file_location("build_wheel", REPO / "scripts" / "build_wheel.py")
    build_wheel = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(build_wheel)
    monkeypatch.setattr(leanexe, "EXES", {"x": "this"})
    toolchain = tmp_path / "toolchain"
    (toolchain / "lib" / "lean").mkdir(parents=True)
    (toolchain / "lib" / "lean" / leanexe.SHARED).write_text("lib")
    monkeypatch.setattr(build_wheel, "lake_link", lambda name: (toolchain, []))
    monkeypatch.setattr(build_wheel, "relink", lambda name, out: shutil.copy(leanexe.path(name), out))
    dest = tmp_path / "_lean"
    build_wheel.bundle(dest)
    got_files = sorted(str(p.relative_to(dest)) for p in dest.rglob("*") if p.is_file())
    expected_files = [
        "bin/x", "bin/x.airlean", f"lib/{leanexe.SHARED}", "src/A/B.lean", "src/X.lean",
        "src/lakefile.toml",
    ]
    if "bin/cadical" in got_files:
        expected_files = sorted([*expected_files, "bin/cadical", "bin/cadical.airlean"])
    if (REPO / "NOTICE").is_file():
        expected_files = sorted([*expected_files, "licenses/NOTICE"])
    assert got_files == expected_files

    monkeypatch.setattr(leanexe, "BUNDLED", True)
    monkeypatch.setattr(leanexe, "LEAN", dest / "src")
    monkeypatch.setattr(leanexe, "BIN", dest / "bin")
    monkeypatch.setattr(leanexe, "lake", lambda: pytest.fail("a wheel asks no lake"))
    new_process(monkeypatch)
    assert leanexe.require("x", "this") == dest / "bin" / "x"
    stale = "x is stale: not built from the installed Lean sources"
    (dest / "src" / "A" / "B.lean").write_text("def b := 2\n")      # an edited source
    new_process(monkeypatch)
    assert leanexe.stale("x") == stale
    with pytest.raises(ToolError, match=f"this needs `lake exe x`: {stale}"):
        leanexe.require("x", "this")
    (dest / "bin" / "x.airlean").write_text(leanexe.bundle_stamp(dest / "bin" / "x"))  # rebuilt
    assert leanexe.stale("x") == ""
    (dest / "lib" / leanexe.SHARED).write_text("another lib")        # another library
    assert leanexe.stale("x") == stale
    # Same-size 1-byte tamper in libleanshared.dylib must still be caught by SHA-256 (exit 4)
    (dest / "lib" / leanexe.SHARED).write_text("lic")
    assert leanexe.stale("x") == stale
    with pytest.raises(ToolError, match=f"this needs `lake exe x`: {stale}"):
        leanexe.require("x", "this")
    (dest / "lib" / leanexe.SHARED).write_text("lib")
    assert leanexe.stale("x") == ""
    # Same-size 1-byte tamper in executable must also be caught by SHA-256 (exit 4)
    (dest / "bin" / "x").write_text("exf")
    assert leanexe.stale("x") == stale
    with pytest.raises(ToolError, match=f"this needs `lake exe x`: {stale}"):
        leanexe.require("x", "this")
    (dest / "bin" / "x").write_text("exe")
    assert leanexe.stale("x") == ""
    stamp_parts = (dest / "bin" / "x.airlean").read_text().strip().split()
    assert stamp_parts[0] == "sha256" and len(stamp_parts) == 4 and all(len(h) == 64 for h in stamp_parts[1:])
    (dest / "bin" / "x").write_text("exe, cut")                      # another executable
    assert leanexe.stale("x") == stale
    (dest / "bin" / "x.airlean").unlink()
    assert leanexe.stale("x") == stale


def test_wheel_bundle_reproducible_across_two_builds():
    """Relinking a real Lean executable twice in separate folders yields identical SHA-256 hashes."""
    spec = importlib.util.spec_from_file_location("build_wheel_repro", REPO / "scripts" / "build_wheel.py")
    bw = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(bw)
    hashes = bw.verify_reproducible(("verdictcheck",))
    expected_keys = {
        f"lib/{leanexe.SHARED}",
        f"bin/{leanexe.PROD_BIN}",
        f"bin/{leanexe.PROD_BIN}.airlean",
        "bin/verdictcheck",
    }
    if "bin/cadical" in hashes:
        expected_keys |= {"bin/cadical", "bin/cadical.airlean"}
    expected_keys |= {k for k in hashes if k.startswith("licenses/")}
    assert any(k.startswith("licenses/") for k in hashes)
    assert set(hashes) == expected_keys
    assert all(len(h) == 64 for h in hashes.values())


def test_run_rejects_stale_managed_executable(tree, monkeypatch):
    """Direct leanexe.run() calls reject stale managed EXES instead of running old binaries."""
    monkeypatch.setattr(leanexe, "EXES", {"x": "this"})
    monkeypatch.setattr(leanexe, "stale", lambda name: f"{name} is stale")
    with pytest.raises(ToolError, match="x is stale"):
        leanexe.run(leanexe.path("x"), ["ping"])
    with pytest.raises(ToolError, match="x is stale"):
        leanexe.run("x", ["ping"])


def test_all_lean_spawn_sites_set_abort_on_panic():
    """Every Lean subprocess spawn site sets LEAN_ABORT_ON_PANIC=1 so panics never exit 0."""
    for rel in ("airlean/lean/exe.py", "airlean/lean/stageb.py", "airlean/engine/verify.py", "airlean/checks/prove.py"):
        src = (REPO / rel).read_text()
        assert "LEAN_ABORT_ON_PANIC" in src, f"{rel} must set LEAN_ABORT_ON_PANIC=1"


def test_every_required_lean_exe_is_in_exes():
    """Every executable requested via leanexe.require/path in airlean/ is registered in EXES."""
    import re
    pat = re.compile(r'leanexe\.(?:require|path)\(\s*"([a-zA-Z0-9_-]+)"')
    found = set()
    for py in (REPO / "airlean").rglob("*.py"):
        found.update(pat.findall(py.read_text()))
    assert found <= set(leanexe.EXES), f"unregistered Lean executables: {found - set(leanexe.EXES)}"


def test_tool_error_and_mismatch_propagate_in_opcheck(tmp_path, monkeypatch):
    """ToolError and Mismatch from Lean are never downgraded to SUSPECT in opcheck."""
    import json
    import zipfile

    import numpy as np

    from airlean.dispatch import BufferBinding, Dispatch
    from airlean.gpu import opcheck

    bundle = tmp_path / "b.zip"
    with zipfile.ZipFile(bundle, "w") as zf:
        arr = np.array([1.0], dtype=np.float32)
        zf.writestr("a0.bin", arr.tobytes())
        zf.writestr("gpu_out.bin", arr.tobytes())
        zf.writestr("cpu_out.bin", arr.tobytes())
        tmeta = {"__tensor__": "a0", "dtype": "float32", "shape": [1], "strides": [1], "offset": 0}
        zf.writestr("meta.json", json.dumps({
            "op": "aten.sum.dim_IntList", "args": [tmeta, [-1], False], "kwargs": {},
            "out_idx": 0, "kind": "value", "where": [0],
            "gpu_out": {**tmeta, "__tensor__": "gpu_out"},
            "cpu_out": {**tmeta, "__tensor__": "cpu_out"},
            "reps": 3, "python": sys.executable,
        }))
    rec = tmp_path / "rec.jsonl"
    rec.write_text("")
    (tmp_path / "rec.jsonl.meta.jsonl").write_text(json.dumps({
        "phase": "mark",
        "label": "airlean:opdiff " + json.dumps({
            "op": "aten.sum.dim_IntList", "lo": 0, "hi": 1, "out_idx": 0, "kind": "value",
            "dtype": "float32", "out_dtype": "float32", "where": [0], "gpu_val": 2.0,
            "cpu_val": 1.0, "n_bad": 1, "n_total": 1, "reps": 3, "bundle": str(bundle),
        }),
    }) + "\n")
    ds = [Dispatch(kernel="k", grid=(1, 1, 1), threads_per_threadgroup=(1, 1, 1),
                   buffers=[BufferBinding(index=0, length=4, data=b"\x00" * 4, data_valid=True)], seq=0)]

    monkeypatch.setattr(opcheck.leanfuzz, "run", lambda *_a, **_kw: (_ for _ in ()).throw(ToolError("stale fuzzcheck")))
    with pytest.raises(ToolError, match="stale fuzzcheck"):
        opcheck.findings(rec, ds, fresh_replay=False)

    monkeypatch.setattr(opcheck.leanfuzz, "run", lambda *_a, **_kw: (_ for _ in ()).throw(leanexe.Mismatch("disagree")))
    with pytest.raises(leanexe.Mismatch, match="disagree"):
        opcheck.findings(rec, ds, fresh_replay=False)


def test_stamp_prebuilt_sha256_verified_without_lake(tree, monkeypatch):
    """`stamp_prebuilt` writes a portable `sha256` stamp checked without `lake` or mtime match,
    and rejects any source edit or binary tamper."""
    leanexe.stamp_prebuilt(("x",))
    stamp = tree / ".lake" / "build" / "bin" / "x.airlean"
    parts = stamp.read_text().strip().split()
    assert parts[0] == "sha256" and len(parts) == 3 and all(len(h) == 64 for h in parts[1:])

    # Accepted without lake even after touching mtime (as artifact archive extraction does).
    exe = tree / ".lake" / "build" / "bin" / "x"
    st = exe.stat()
    import os
    os.utime(exe, ns=(st.st_atime_ns, st.st_mtime_ns + 5_000_000_000))
    monkeypatch.setattr(leanexe, "lake", lambda: None)
    new_process(monkeypatch)
    assert leanexe.stale("x") == ""

    # Tampering with the executable invalidates the stamp immediately.
    orig = exe.read_bytes()
    exe.write_bytes(orig + b"\n# tamper\n")
    new_process(monkeypatch)
    assert leanexe.stale("x") == "x not checked against its sources (no `lake`)"
    exe.write_bytes(orig)
    new_process(monkeypatch)
    assert leanexe.stale("x") == ""

    # Editing any Lean source invalidates the stamp immediately.
    (tree / "lakefile.toml").write_text('name = "edited"\n')
    new_process(monkeypatch)
    assert leanexe.stale("x") == "x not checked against its sources (no `lake`)"


