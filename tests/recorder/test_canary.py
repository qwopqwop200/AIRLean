"""Per-run canaries (airlean.gpu.canary): a run with the GPU on whose
out-of-bounds canary is not CONFIRMED, or whose racy pair is not DEFINITE, exits 4, never 0."""
from collections import Counter

import pytest

from airlean import analyze, cli, hazard
from airlean.analyze import Analysis, Coverage
from airlean.errors import OK, TOOL
from airlean.gpu import canary


def _analyze(monkeypatch, tmp_path, *args):
    """`airlean analyze` of a one-launch recording with stubbed stages; returns (exit code, the
    `gpu` argument the stages got)."""
    rec = tmp_path / "r.jsonl"
    rec.write_text(canary._launch("canary_inb").to_json() + "\n")
    seen = {}

    def stages(ds, **kw):
        seen.update(kw)
        # its one stage A replay completed (with --no-sem, none would be exit 3)
        return Analysis(coverage=Coverage(launches=1, full=1), stats=Counter({"gpu:ok": 1}))
    monkeypatch.setattr(analyze, "analyze_dispatches", stages)
    return cli.main(["analyze", str(rec), *args]), seen.get("gpu")


@pytest.fixture
def gpu_on(monkeypatch):
    """The stages are stubs: the GPU stage is on even where AIRLEAN_NO_GPU is set (CI)."""
    monkeypatch.delenv("AIRLEAN_NO_GPU", raising=False)


@pytest.mark.usefixtures("gpu_on")
def test_missed_canary_is_a_tool_failure(monkeypatch, tmp_path, capsys):
    monkeypatch.setattr(canary, "validation_failures", lambda **kw: ["validation canary missed"])
    assert _analyze(monkeypatch, tmp_path) == (TOOL, True)
    out, err = capsys.readouterr()
    assert "GPU validation: ran; self-check FAILED (a planted bug was not reported)" in out
    assert "airlean: tool failure: validation canary missed" in err


@pytest.mark.usefixtures("gpu_on")
@pytest.mark.parametrize("args,ordering", [((), True), (("--no-hazard",), False), (("--no-sem",), False)])
def test_ordering_canary_runs_with_the_checker(monkeypatch, tmp_path, capsys, args, ordering):
    """The racy pair needs the ordering checker with access sets: skipped with --no-hazard or
    --no-sem."""
    monkeypatch.setattr(canary, "ordering_failures", lambda: ["ordering canary missed"])
    assert _analyze(monkeypatch, tmp_path, *args)[0] == (TOOL if ordering else OK)
    if not ordering:
        assert "GPU validation: ran; self-check passed" in capsys.readouterr().out


@pytest.mark.usefixtures("gpu_on")
def test_canary_that_cannot_run_is_missed(monkeypatch, tmp_path, capsys):
    def boom(**kw):
        raise RuntimeError("no Metal device")
    monkeypatch.setattr(canary, "validation_failures", boom)
    assert _analyze(monkeypatch, tmp_path)[0] == TOOL
    assert ("the GPU validation canary could not run: RuntimeError: no Metal device"
            in capsys.readouterr().err)


@pytest.mark.parametrize("flag,env,why", [(True, False, "--no-gpu"), (False, True, "AIRLEAN_NO_GPU is set")])
def test_without_gpu_canaries_are_skipped(monkeypatch, tmp_path, capsys, flag, env, why):
    def never(**kw):
        raise AssertionError("canary started without the GPU")
    monkeypatch.setattr(canary, "validation_failures", never)
    monkeypatch.setattr(canary, "ordering_failures", never)
    if env:
        monkeypatch.setenv("AIRLEAN_NO_GPU", "1")
    else:
        monkeypatch.delenv("AIRLEAN_NO_GPU", raising=False)
    assert _analyze(monkeypatch, tmp_path, *(["--no-gpu"] if flag else [])) == (OK, False)
    assert f"GPU validation: not run ({why})" in capsys.readouterr().out


@pytest.mark.toolchain
def test_ordering_canary(monkeypatch):
    """The real ordering canary fires, and misses when the checker stops giving DEFINITE."""
    assert canary.ordering_checks() == []
    run = hazard.lean._run

    def no_definite(q):         # hazardcheck stops answering DEFINITE races
        ans = run(q)
        ans["race"] = [[a[0], a[1], "suspect"] if isinstance(a, list) else a for a in ans.get("race", [])]
        return ans
    monkeypatch.setattr(hazard.lean, "_run", no_definite)
    assert [m.split(" (")[0] for m in canary.ordering_checks()] == ["the ordering canary"]


@pytest.mark.toolchain
def test_stageb_canary(monkeypatch):
    """The real Stage B canary finds DEFINITE oob-write on canary_oob and nothing on canary_inb."""
    assert canary.stageb_failures() == []
    monkeypatch.setenv(canary.BREAK_ENV, "stageb")
    msgs = canary.stageb_failures()
    assert len(msgs) == 1 and "Stage B evaluator canary" in msgs[0]


# ---------------------------------------------------------------- GPU

@pytest.mark.gpu
def test_validation_canary_fires_and_break_is_caught(monkeypatch):
    assert canary.validation_failures() == []
    monkeypatch.setenv(canary.BREAK_ENV, "validation")
    msgs = canary.validation_failures()
    assert len(msgs) == 4 and all("was not CONFIRMED (replay status ok)" in m for m in msgs), msgs


@pytest.mark.gpu
@pytest.mark.toolchain
@pytest.mark.parametrize("broken", [False, True])
def test_breaking_validation_exits_4(tmp_path, monkeypatch, capsys, broken):
    """Acceptance: `analyze` with the GPU on exits 4 when the validation layer is off."""
    monkeypatch.delenv("AIRLEAN_NO_GPU", raising=False)
    if broken:
        monkeypatch.setenv(canary.BREAK_ENV, "validation")
    rec = tmp_path / "r.jsonl"
    rec.write_text(canary._launch("canary_inb").to_json() + "\n")
    assert cli.main(["analyze", str(rec), "--workers", "1", "--repeats", "0"]) == (TOOL if broken else OK)
    assert ("the Metal validation layer may not be running" in capsys.readouterr().err) == broken
