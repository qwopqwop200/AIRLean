"""Model-level targets (airlean/targets/models.py, scripts/model_targets.py), without a GPU:
every target definition parses, and the summary row and its no-false-positive rule."""
from __future__ import annotations

import ast
import runpy
from dataclasses import replace
from pathlib import Path

import pytest

from airlean.targets.models import MAKE, TARGETS, VENVS, command

SCRIPT = Path(__file__).resolve().parents[1] / "scripts" / "model_targets.py"


@pytest.mark.parametrize("name", list(TARGETS))
def test_target_parses(name):
    t = TARGETS[name]
    argv = command(t, Path("/m"), Path("/src"), Path("/venvs"))
    if t.runtime in ("llama", "whisper"):
        kind, *rest = t.source
        assert (kind, len(rest)) in (("hf", 2), ("make", 1))
        if kind == "make":
            ast.parse(MAKE[rest[0]][0])
        binary = {"llama": "llama-completion", "whisper": "whisper-cli"}[t.runtime]
        assert argv[:3] == [f"/src/build/bin/{binary}", "-m", f"/m/{t.program}"]
    else:
        ast.parse(t.program)
        assert argv == [f"/venvs/{VENVS[t.runtime]}/bin/python", "-c", t.program]


def test_row_and_unexpected_findings():
    row = runpy.run_path(str(SCRIPT))["row"]
    doc = {"exit_code": 1, "notes": [], "coverage": {"launches": 10, "full": 4, "represented": 3,
                                                "generated_inputs": 1, "not_analysed": {"unsupported": 2}},
           "findings": [{"tier": "definite", "kind": "oob", "kernel": "k"},
                        {"tier": "suspect", "kind": "race", "kernel": "j"}]}
    assert row(doc) == {"launches": 10, "analysed_share": 0.8, "exact_share": 0.4, "represented": 3,
                        "generated_inputs": 1, "exit": 1, "notes": [],
                        "not_analysed": {"unsupported": 2}, "findings": ["definite oob k"]}


def _module(path, name):
    import importlib.util
    spec = importlib.util.spec_from_file_location(name, path)
    m = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(m)
    return m


@pytest.mark.parametrize("code, want", [(0, 0), (3, 4), (4, 4)])
def test_a_check_run_that_was_not_trustworthy_is_a_failure(monkeypatch, code, want):
    """`check` exit 3 (the program crashed) or 4 (tool failure) with a findings document is no
    clean run: the script fails (exit 4) instead of passing the target."""
    mt = _module(SCRIPT, "model_targets")
    name = next(iter(TARGETS))
    monkeypatch.setattr(mt, "check", lambda *a, **kw: {"exit": code, "notes": [], "findings": []})
    assert mt.main([name]) == want


def test_a_known_finding_does_not_hide_an_untrusted_run(monkeypatch):
    """A finding wins check's exit code (1) over 3 and 4, so a target whose known bug fires
    exits 1 even when its program crashed: the notes still say so, and the target fails."""
    mt = _module(SCRIPT, "model_targets")
    name, known = next(iter(TARGETS)), "definite div-by-zero kernel_x"
    monkeypatch.setitem(TARGETS, name, replace(TARGETS[name], known=(known,)))
    monkeypatch.setattr(mt, "check", lambda *a, **kw: {"exit": 1, "findings": [known],
                                                       "notes": ["run not trustworthy: the program crashed"]})
    assert mt.main([name]) == 4
    monkeypatch.setattr(mt, "check", lambda *a, **kw: {"exit": 1, "findings": [known], "notes": []})
    assert mt.main([name]) == 0


@pytest.mark.parametrize("code, want", [(0, 0), (3, 4), (4, 4)])
def test_fp_sweep_counts_an_untrusted_check_run_as_failed(monkeypatch, tmp_path, code, want):
    sweep = _module(SCRIPT.parent / "fp_sweep" / "run.py", "fp_sweep_run")
    row = {"name": "x", "library": "l", "exit": code, "launches": 1, "analysed_share": 1.0, "exact_share": 1.0,
           "counts": {"confirmed": 0, "definite": 0, "suspect": 0}, "wall_s": 1, "peak_rss_mb": 1, "findings": []}
    monkeypatch.setattr(sweep, "run", lambda name, out: dict(row, name=name))
    assert sweep.main([next(iter(sweep.WORKLOADS)), "--out", str(tmp_path)]) == want
