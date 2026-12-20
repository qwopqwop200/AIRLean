"""Exit 4 when AIRLean could not do its job: a worker pool that dies
twice, a missing Metal toolchain, `--symbolic` without symbcheck. One test per missing dependency."""
import os
from pathlib import Path

import pytest

from airlean import analyze, cli
from airlean.air import compile as air_compile
from airlean.air.compile import CompileError
from airlean.dispatch import Dispatch
from airlean.engine.pipeline import DispatchReport, missing_tool
from airlean.errors import TOOL, RunStatus, ToolError, exit_code

MARKER = "AIRLEAN_TEST_POOL_MARKER"


# ---------------------------------------------------------------- worker pool
# Workers run in spawned processes, which import these functions from this module.

def _ok(args):
    r = DispatchReport(dispatch=args[0], ll="k.ll", how="test")
    r.tgs = (1, 1)
    return r


def _die_once(args):
    marker = Path(os.environ[MARKER])
    if not marker.exists():
        marker.write_text("")
        os._exit(1)
    return _ok(args)


def _die_always(args):
    os._exit(1)


def _launches(n=3):
    return [Dispatch(kernel=f"k{i}", grid=(1, 1, 1), seq=i) for i in range(n)]


def test_dead_pool_is_retried_once(monkeypatch, tmp_path):
    monkeypatch.setenv(MARKER, str(tmp_path / "died"))
    monkeypatch.setattr(analyze, "_sem_one", _die_once)
    st = RunStatus()
    reps = analyze._sem_parallel(_launches(), 60, 2, None, status=st)
    assert (tmp_path / "died").exists()
    assert sorted(r.dispatch.kernel for r in reps) == ["k0", "k1", "k2"]
    assert all(r.how == "test" for r in reps) and not st.tool_failures


def test_pool_that_dies_twice_exits_4(monkeypatch):
    monkeypatch.setattr(analyze, "_sem_one", _die_always)
    st = RunStatus()
    ds = _launches()
    reps = analyze._sem_parallel(ds, 60, 2, None, status=st)
    assert len(reps) == 3 and all(r.how == "worker crashed" and r.error for r in reps)
    assert st.tool_failures == ["the interpreter worker pool died twice; 3 of 3 launch signatures "
                                "not analysed"]
    assert analyze.coverage(ds, reps).not_analysed == {"interpreter error": 3}
    assert exit_code([], st) == TOOL


# ---------------------------------------------------------------- Metal toolchain

SRC = "kernel void k(device int* o [[buffer(0)]]) { o[0] = %d; }\n"


def _recording(tmp_path, ds):
    rec = tmp_path / "r.jsonl"
    rec.write_text("".join(d.to_json() + "\n" for d in ds))
    return rec


@pytest.mark.parametrize("workers", [1, 2])
def test_missing_toolchain_exits_4_naming_the_tool(monkeypatch, tmp_path, capsys, workers):
    monkeypatch.setenv("PATH", str(tmp_path))          # no xcrun
    monkeypatch.setenv("AIRLEAN_OUT", str(tmp_path))
    monkeypatch.setattr(air_compile, "_VERSION", None)
    rec = _recording(tmp_path, [Dispatch(kernel="k", grid=(1, 1, 1), source=SRC % os.getpid())])
    code = cli.main(["analyze", str(rec), "--no-gpu", "--no-hazard", "--workers", str(workers)])
    err = capsys.readouterr().err
    assert code == TOOL
    assert err.startswith("airlean: tool failure: the Metal toolchain is missing: `xcrun` cannot")
    assert err.count("\n") == 1


def test_missing_metal_tool_is_named():
    cmd = ["xcrun", "-sdk", "macosx", "metal", "--version"]
    for err in ('xcrun: error: unable to find utility "metal", not a developer tool or in PATH',
                "error: cannot execute tool 'metal' due to missing Metal Toolchain"):
        assert missing_tool(CompileError("metal failed (exit 72)", cmd, err, 72)) == "xcrun metal"
    # an ordinary compile error is the kernel's, not a missing tool
    assert missing_tool(CompileError("metal failed (exit 1)", cmd, "error: expected ';'", 1)) is None


# ---------------------------------------------------------------- symbcheck

def test_symbolic_without_leaneval_exits_4(monkeypatch, tmp_path, capsys):
    monkeypatch.setattr("airlean.lean.exe.BIN", Path("/nonexistent"))
    monkeypatch.setattr("airlean.lean.stageb.ready", lambda: None)    # else leaneval is missed first
    rec = _recording(tmp_path, [])
    assert cli.main(["analyze", str(rec), "--symbolic", "--no-gpu", "--no-hazard"]) == TOOL
    assert "needs `lake exe leaneval`" in capsys.readouterr().err
    with pytest.raises(ToolError):
        analyze.analyze_dispatches([], gpu=False, symb=True)
    # check stops before it runs the program
    monkeypatch.setattr(cli, "_record",
                        lambda *a, **kw: pytest.fail("recorded although leaneval is missing"))
    assert cli.main(["check", "--symbolic", "--out", str(tmp_path / "c.jsonl"), "-c", "pass"]) == TOOL


def test_symbolic_stage_error_is_a_tool_failure(monkeypatch):
    d = Dispatch(kernel="k", grid=(1, 1, 1))
    r = _ok((d,))
    r.symb_error = "ImportError: no symb"
    monkeypatch.setattr(analyze, "_sem_parallel", lambda *a, **kw: [r])
    a = analyze.analyze_dispatches([d], gpu=False, symb=True)
    assert a.status.tool_failures == ["the symbolic stage failed on 1 launch signatures "
                                      "(ImportError: no symb)"]


@pytest.mark.parametrize("exc_cls, msg", [
    (ToolError, "leaneval crashed"),
    ("Mismatch", "monitor refuted finding"),
])
def test_stage_b_tool_error_and_mismatch_propagate_not_silent_clean(monkeypatch, tmp_path, exc_cls, msg):
    """ToolError / Mismatch from leanstageb.run_dispatch must never be swallowed into rep.error."""
    from airlean.engine import pipeline
    from airlean.lean import exe as leanexe
    from airlean.lean import stageb as leanstageb
    cls = leanexe.Mismatch if exc_cls == "Mismatch" else exc_cls
    ll = tmp_path / "k.ll"
    ll.write_text("define void @k() { ret void }\n")
    d = Dispatch(kernel="k", grid=(1, 1, 1), threads_per_threadgroup=(1, 1, 1))
    monkeypatch.setattr(pipeline, "ll_for_dispatch", lambda *a, **kw: (ll, "test"))
    monkeypatch.setattr(leanstageb, "run_dispatch", lambda *a, **kw: (_ for _ in ()).throw(cls(msg)))
    with pytest.raises(cls, match=msg):
        pipeline.analyze_dispatch(d, None)


def test_tool_error_not_swallowed_by_auxiliary_air_helpers(monkeypatch):
    """Missing Metal toolchain / broken Lean binary ToolError must propagate from helper loaders."""
    from airlean.checks import nan
    from airlean.engine import pipeline
    from airlean.gpu import check as gpucheck
    d = Dispatch(kernel="k", grid=(1, 1, 1), source="kernel void k() {}")
    boom = lambda *a, **kw: (_ for _ in ()).throw(ToolError("missing xcrun metal"))  # noqa: E731
    monkeypatch.setattr(pipeline, "ll_for_dispatch", boom)
    monkeypatch.setattr(pipeline, "linked_ll_for_dispatch", boom)
    with pytest.raises(ToolError, match="missing xcrun metal"):
        gpucheck._ll_of(d)
    with pytest.raises(ToolError, match="missing xcrun metal"):
        nan._types(d, {})
    with pytest.raises(ToolError, match="missing xcrun metal"):
        analyze._data_dep_for_repeated({"sig": [d, d]})


def test_symbolic_stage_unexpected_error_is_not_silently_dropped(monkeypatch, tmp_path):
    """Unexpected exceptions in check_all_threads propagate so analyze._sem_one records symb_error."""
    from airlean.engine import pipeline
    from airlean.symb import check as symb_check
    ll = tmp_path / "k.ll"
    ll.write_text("define void @k() { ret void }\n")
    d = Dispatch(kernel="k", grid=(1, 1, 1), threads_per_threadgroup=(1, 1, 1))
    monkeypatch.setattr(pipeline, "linked_ll_for_dispatch", lambda *a, **kw: (ll, "test"))
    monkeypatch.setattr(symb_check, "check_all_threads",
                        lambda *a, **kw: (_ for _ in ()).throw(RuntimeError("unexpected symb crash")))
    with pytest.raises(RuntimeError, match="unexpected symb crash"):
        symb_check.symbolic_stage([d])


def test_export_interpreter_verifies_seals(monkeypatch, tmp_path):
    """export.interpreter must verify verdict seals so unsealed DEFINITE findings fail closed."""
    from types import SimpleNamespace

    from airlean.dispatch import DEFINITE, Finding
    from airlean.engine import pipeline
    from airlean.report import export
    ll = tmp_path / "k.ll"
    ll.write_text("define void @k() { ret void }\n")
    d = Dispatch(kernel="k", grid=(1, 1, 1), threads_per_threadgroup=(1, 1, 1))
    forged = Finding(kind="oob-read", tier=DEFINITE, kernel="k", line=1, message="forged",
                     details={"source": "sem", "rule": "out-of-bounds", "offset": 4, "bytes": 4, "size": 4,
                              "lean": "verified"})
    rep = DispatchReport(dispatch=d, ll=str(ll), how="test", findings=[forged])
    monkeypatch.setattr(export, "standalone", lambda _b: d)
    monkeypatch.setattr(pipeline, "analyze_dispatch", lambda *a, **kw: rep)
    monkeypatch.setattr("airlean.engine.verify.lean_replay", lambda *a, **kw: None)
    monkeypatch.setattr("airlean.engine.findings.guard_tiers", lambda fs: fs)
    with pytest.raises(ToolError, match="seal"):
        export.interpreter(SimpleNamespace(ll=ll))


def test_served_rejects_deleted_ll_and_airindex_recovers_corrupt_json(tmp_path):
    """`_served` misses when cached `.ll` is gone, and `AirIndex` recovers from corrupt index.json."""
    from airlean import analyze
    from airlean.engine.pipeline import AirIndex

    ll = tmp_path / "k.ll"
    ll.write_text("define void @k() {\n  ret void\n}\n")
    d = Dispatch(kernel="k", grid=(1, 1, 1), threads_per_threadgroup=(1, 1, 1))
    entry = {
        "ll": str(ll), "how": "source", "unsupported": None, "steps": 1,
        "tgs": [[0, 0, 0]], "time_limited": False, "findings": [], "symb_findings": [],
    }
    assert analyze._served(entry, d) is not None
    ll.unlink()
    assert analyze._served(entry, d) is None

    ll_dir = tmp_path / "ll"
    ll_dir.mkdir()
    (ll_dir / "a.ll").write_text("define void @kern_a() {\n  ret void\n}\n")
    (ll_dir / "index.json").write_text("{corrupt json")
    idx = AirIndex([ll_dir])
    assert idx.find("kern_a") == (ll_dir / "a.ll").resolve()


def test_controllability_and_patch_propagate_mismatch_and_arch_lint_clean(monkeypatch, tmp_path):
    """Lean `Mismatch` propagates from controllability, patch binds `ToolError`/`Mismatch`, and arch_lint passes."""
    import importlib.util

    from airlean.checks import controllability
    from airlean.dispatch import DEFINITE, BufferBinding, Finding
    from airlean.lean.exe import Mismatch
    from airlean.paths import REPO
    from airlean.report import patch

    ll = tmp_path / "k.ll"
    ll.write_text("define void @k(i32 addrspace(1)* %a) {\n  ret void\n}\n")
    d = Dispatch(
        kernel="k", grid=(1, 1, 1), threads_per_threadgroup=(1, 1, 1),
        buffers=[BufferBinding(0, 4, data=b"\x01\x00\x00\x00", data_valid=True)],
    )
    f = Finding(
        kind="oob-write", tier=DEFINITE, kernel="k", message="oob", line=2,
        address="buffer(0) offset 4", thread=((0, 0, 0), (0, 0, 0)),
        details={"rule": "out-of-bounds", "alloc": "buffer(0)", "offset": 4, "bytes": 4, "size": 4},
    )
    monkeypatch.setattr(
        controllability.leanstageb, "run_dispatch",
        lambda *a, **kw: (_ for _ in ()).throw(Mismatch("lean refuted")),
    )
    with pytest.raises(Mismatch, match="lean refuted"):
        controllability.check_finding(f, d, str(ll))

    spec = importlib.util.spec_from_file_location("arch_lint", REPO / "scripts" / "arch_lint.py")
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    assert mod.check_all(REPO) == []
    assert patch.ToolError is ToolError and patch.Mismatch is Mismatch
