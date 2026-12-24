"""Test selection by environment.

Markers (registered in pyproject.toml):
  gpu        needs a Metal device (real GPU replay, recorder, MLX/PyTorch on the GPU)
  corpus     needs local data that is not committed: the paths given as the marker's
             arguments (`@pytest.mark.corpus(TORCH215)`), by default the MLX AIR corpus
             (`airlean setup --mlx-air head`). Tests do not skip themselves for missing
             data; they name it here, so that `-m "not corpus"` leaves them out
  slow       takes more than ~30 s
  toolchain  needs the Metal compiler (`xcrun metal`); no GPU needed
  lean       builds lean/ targets of its own or runs the Lean toolchain (`lake`) itself
  golden     golden verdict snapshots (tests/core/test_golden.py); GPU-free, in the fast suite

`gpu`, `corpus` and `toolchain` tests are skipped automatically when the requirement is missing.
With AIRLEAN_REQUIRE_TOOLCHAIN=1 (set by scripts/preflight.sh) a missing toolchain is an error.
Lean decides every verdict, so every test needs the Lean executables: the session builds them
(`_lean_built`); without `lake` the tests that reach a decider fail with its ToolError, which
names `airlean setup --lean`. No test is skipped for want of Lean.
CI (scripts/preflight.sh, after `lake build` in lean/) runs:  AIRLEAN_REQUIRE_TOOLCHAIN=1 AIRLEAN_SKIP_LOG=... pytest -m "not gpu and not corpus and not slow" -k "not test_lean_eval_speed" (see scripts/preflight.sh)
"""
from __future__ import annotations

import functools
import glob
import os
import subprocess
import sys
from pathlib import Path

import pytest

TESTS = Path(__file__).resolve().parent
_TEST_SUBDIRS = ("cli", "core", "fuzz", "hazard", "lean", "recorder", "sem", "symb", "targets")
for _d in (TESTS, *(TESTS / s for s in _TEST_SUBDIRS)):
    if str(_d) not in sys.path:
        sys.path.insert(0, str(_d))   # tests import helpers from tests/ and sibling test modules

if os.environ.get("AIRLEAN_LEANDIFF"):   # export every interpreter launch as a leandiff case
    import leandiff  # (tests/leandiff.py), before a test imports run_dispatch
    leandiff.capture_all()


@functools.cache
def metal_device() -> str | None:
    """Name of the default Metal device, or None."""
    if os.environ.get("AIRLEAN_NO_GPU"):
        return None
    try:
        import Metal
        dev = Metal.MTLCreateSystemDefaultDevice()
    except Exception:  # noqa: BLE001
        return None
    return str(dev.name()) if dev is not None else None


@functools.cache
def metal_toolchain() -> bool:
    try:
        r = subprocess.run(["xcrun", "-sdk", "macosx", "metal", "--version"], capture_output=True,
                           text=True, timeout=120)
    except (OSError, subprocess.TimeoutExpired):
        return False
    return r.returncode == 0


def compile_test_kernel(path: Path | str, *, std: str | None = None,
                        out_dir: Path | str | None = None) -> Path:
    """Compile a kernel under tests/kernels/, falling back to the precompiled Metal 4.1 AIR
    fixture for sem_sync.metal when the installed toolchain predates Metal 4.1."""
    from airlean.air.compile import compile_metal, std_supported
    p = Path(path)
    if p.name == "sem_sync.metal" and not std_supported("metal4.1"):
        import gzip

        from airlean.paths import OUT
        dst = Path(out_dir) if out_dir is not None else OUT / "cache" / "compile"
        dst.mkdir(parents=True, exist_ok=True)
        out = dst / "sem_sync_metal41.ll"
        if not out.exists() or out.stat().st_size == 0:
            out.write_bytes(gzip.decompress((TESTS / "fixtures" / "sem_sync_metal41.ll.gz").read_bytes()))
        return out
    return compile_metal(p, std=std, out_dir=out_dir)


@functools.cache
def missing_data(paths: tuple) -> str | None:
    """The first of `paths` (default: the MLX AIR corpus) that does not exist, or None."""
    from airlean.paths import mlx_air_dir
    for p in paths or (mlx_air_dir("head"),):
        if not Path(p).exists():
            return str(p)
    return None


def pytest_configure(config):
    """A run over the default test paths also collects the bug folders' own tests
    (airlean.engine.bugdb, `<root>/<ID>/tests/`; their file names are unique across folders), and resolves
    CaDiCaL once in the controller so xdist workers inherit AIRLEAN_CADICAL without racing."""
    if not os.environ.get("AIRLEAN_CADICAL"):
        from airlean.lean import exe as leanexe
        if c := leanexe.cadical():
            os.environ["AIRLEAN_CADICAL"] = c
    os.environ.setdefault("AIRLEAN_PRIVATE_BUGS", "")
    if config.args_source == pytest.Config.ArgsSource.TESTPATHS:
        from airlean.engine import bugdb
        config.args += [str(p) for p in bugdb.paths("tests")]


def pytest_collection_modifyitems(config, items):
    skip_gpu = None if metal_device() else pytest.mark.skip(reason="no Metal device")
    skip_tc = None if metal_toolchain() else pytest.mark.skip(
        reason="Metal toolchain (xcrun metal) not available")
    if skip_tc and os.environ.get("AIRLEAN_REQUIRE_TOOLCHAIN"):
        raise pytest.UsageError("AIRLEAN_REQUIRE_TOOLCHAIN is set but the Metal toolchain (xcrun metal) "
                                "is not available")
    for item in items:
        if skip_gpu and item.get_closest_marker("gpu"):
            item.add_marker(skip_gpu)
        if skip_tc and item.get_closest_marker("toolchain"):
            item.add_marker(skip_tc)
        corpus = item.get_closest_marker("corpus")
        missing = corpus and missing_data(tuple(str(p) for p in corpus.args))
        if missing:
            item.add_marker(pytest.mark.skip(reason=f"local data not available: {missing}"))


def require_gpu_result(g) -> None:
    """The GPU run of a `gpu` test: a timeout (the GPU busy with other work) skips the test, any
    other failure fails it. A device is there (the marker), so an error is the test's or the
    tool's, never a reason to skip."""
    if g.status == "timeout":
        pytest.skip(f"GPU busy: {g.error[:200]}")
    assert g.status == "ok", f"GPU run: {g.status}: {g.error[:2000]}"


_AIRLEAN_LIB_BUILT = False


def _airlean_lib_fresh() -> bool:
    """True when `AIRLean.olean` exists and is at least as new as every Lean source under `lean/AIRLean/`."""
    from airlean.lean import exe as leanexe
    olean = leanexe.LEAN / ".lake" / "build" / "lib" / "lean" / "AIRLean.olean"
    if not olean.exists():
        return False
    mt = olean.stat().st_mtime_ns
    src_root = leanexe.LEAN / "AIRLean"
    root_src = leanexe.LEAN / "AIRLean.lean"
    if root_src.exists() and root_src.stat().st_mtime_ns > mt:
        return False
    return all(p.stat().st_mtime_ns <= mt for p in src_root.rglob("*.lean"))


def _locked_lean_build(targets: tuple[str, ...], timeout: int = 3600):
    """Serialize `lake build` across concurrent pytest-xdist workers via flock."""
    import contextlib
    import fcntl
    import tempfile

    from airlean.lean import exe as leanexe

    lock_dir = leanexe.LEAN / ".lake"
    lock_path = (lock_dir / ".airlean-build.lock") if lock_dir.is_dir() else (Path(tempfile.gettempdir()) / "airlean-lake.lock")
    with open(lock_path, "a+") as fh:
        fcntl.flock(fh.fileno(), fcntl.LOCK_EX)
        try:
            still_needed = tuple(
                t for t in targets
                if (not _airlean_lib_fresh() if t == "AIRLean" else leanexe.stale(t))
            )
            if not still_needed:
                return subprocess.CompletedProcess(["lake", "build"], 0, "", "")
            return leanexe.build(still_needed, capture_output=True, text=True, timeout=timeout)
        finally:
            with contextlib.suppress(OSError):
                fcntl.flock(fh.fileno(), fcntl.LOCK_UN)


@pytest.fixture(scope="session", autouse=True)
def _lean_built():
    """Every Lean executable AIRLean runs is built from the current sources for the session
    (airlean.lean.exe.EXES, `lake build`, about 0.2 s when they are); a failed build fails every
    test, naming why. Without `lake` nothing is built: a test that reaches a decider fails with
    the decider's ToolError (unless prebuilt SHA-256-stamped binaries were provided)."""
    from airlean.lean import exe as leanexe
    if os.environ.get("AIRLEAN_MUTANT_TARGET"):
        return
    if not leanexe.stale(leanexe.PROD_BIN):
        leanexe.ensure_shims(leanexe.BIN, leanexe.EXES)
        return
    if leanexe.lake() is None:
        return
    r = _locked_lean_build(tuple(leanexe.EXES), timeout=3600)
    assert r.returncode == 0, f"lake build of the Lean executables failed: {r.stdout[-2000:]}{r.stderr[-2000:]}"


def lean_bin(*targets: str) -> Path:
    """The folder of the Lean executables (airlean.lean.exe.BIN), after `lake build` of those of
    `targets` the session has not built (`_lean_built` builds airlean.lean.exe.EXES). A failed
    build, or no `lake` for an unbuilt target, fails the test."""
    global _AIRLEAN_LIB_BUILT
    from airlean.lean import exe as leanexe
    lib_requested = "AIRLean" in targets
    rest = tuple(t for t in targets if t not in leanexe.EXES and t != "AIRLean")
    need = [t for t in rest if leanexe.stale(t)]
    if lib_requested and not _AIRLEAN_LIB_BUILT:
        if _airlean_lib_fresh():
            _AIRLEAN_LIB_BUILT = True
        else:
            need.append("AIRLean")
    if need:
        r = _locked_lean_build(tuple(need), timeout=1800)
        assert r.returncode == 0, r.stdout[-2000:] + r.stderr[-2000:]
        if "AIRLean" in need:
            _AIRLEAN_LIB_BUILT = True
    if rest:
        leanexe.ensure_shims(leanexe.BIN, rest)
    return leanexe.BIN


@pytest.fixture(autouse=True)
def _canary_stubs(request, monkeypatch):
    """Every `check`/`analyze` run with the GPU on runs the per-run canaries (airlean.gpu.canary);
    tests not marked gpu get passing stubs, so they neither touch the GPU nor pay for them."""
    if request.node.get_closest_marker("gpu") is None:
        from airlean.gpu import canary
        monkeypatch.setattr(canary, "validation_failures", lambda **kw: [])
        monkeypatch.setattr(canary, "ordering_failures", lambda: [])


@pytest.fixture(autouse=True)
def _check_output(monkeypatch, tmp_path_factory):
    """`check` makes its recording under recordings("check") and saves its findings under
    results("check"): in tests, a temporary folder instead of out/. Commands do not trim the
    real out/cache (paths.trim_cache; tests/core/test_cache_cap.py tests it). Each test has a result
    cache of its own (airlean.engine.cache): an entry of another test could hide a monkeypatch."""
    import uuid

    from airlean import paths
    from airlean.engine import cache
    monkeypatch.setattr(paths, "trim_cache", lambda *a, **kw: 0)
    base = tmp_path_factory.getbasetemp() / "out"
    monkeypatch.setattr(cache, "ROOT", base / "result-cache" / uuid.uuid4().hex)
    monkeypatch.setattr(paths, "recordings", lambda *p: base.joinpath("recordings", *p))
    monkeypatch.setattr(paths, "results", lambda *p: base.joinpath("results", *p))


_SKIPPED: dict[str, str] = {}


def pytest_collectreport(report):
    if report.skipped:
        _SKIPPED[report.nodeid] = str(report.longrepr)


def pytest_runtest_logreport(report):
    if report.skipped and not hasattr(report, "wasxfail"):
        reason = report.longrepr[2] if isinstance(report.longrepr, tuple) and len(report.longrepr) >= 3 else str(report.longrepr)
        _SKIPPED[report.nodeid] = str(reason)


def pytest_sessionfinish(session, exitstatus):
    path = os.environ.get("AIRLEAN_SKIP_LOG")
    if not path:
        return
    import json
    p = Path(path)
    p.parent.mkdir(parents=True, exist_ok=True)
    wid = os.environ.get("PYTEST_XDIST_WORKER")
    if wid:
        wp = p.with_name(f"{p.name}.{wid}.json")
        tmp = wp.with_suffix(".tmp")
        tmp.write_text(json.dumps(dict(sorted(_SKIPPED.items())), indent=1) + "\n")
        os.replace(tmp, wp)
        return
    merged = dict(_SKIPPED)
    for wp in sorted(p.parent.glob(f"{glob.escape(p.name)}.*.json")):
        try:
            merged.update(json.loads(wp.read_text()))
        except (OSError, json.JSONDecodeError):
            pass
        wp.unlink(missing_ok=True)
    tmp = p.with_suffix(".tmp")
    tmp.write_text(json.dumps(dict(sorted(merged.items())), indent=1) + "\n")
    os.replace(tmp, p)
