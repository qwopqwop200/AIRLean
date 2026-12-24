"""Native compiled Lean 4 test suite (`airlean-test native-suite`) plus salvaged Python-side
contract tests from the 18 retired pure-Lean pytest wrappers.
"""
from __future__ import annotations

import subprocess
from pathlib import Path

import pytest
from conftest import lean_bin

from airlean.lean import exe as leanexe
from airlean.report import perf

REPO = Path(__file__).resolve().parents[2]
LEAN_DIR = REPO / "lean"


@pytest.mark.lean
def test_native_suite_all():
    """Run all 20 compiled native Lean 4 test suites via `airlean-test native-suite`."""
    lean_bin("native-suite")
    r = subprocess.run(
        leanexe.cmd("native-suite"),
        cwd=REPO,
        capture_output=True,
        text=True,
        timeout=120,
    )
    assert r.returncode == 0, f"native-suite failed:\n{r.stdout}\n{r.stderr}"
    assert "native-suite: 20/20 passed" in r.stdout, r.stdout
    assert "FAIL " not in r.stdout, r.stdout


@pytest.mark.lean
def test_native_suite_subset_filter():
    """Verify `airlean-test native-suite [SUBSET ...]` filters suites and rejects unknown names."""
    lean_bin("native-suite")
    r = subprocess.run(
        leanexe.cmd("native-suite", "relsim", "opt-gate"),
        cwd=REPO,
        capture_output=True,
        text=True,
        timeout=60,
    )
    assert r.returncode == 0, f"filtered native-suite failed:\n{r.stdout}\n{r.stderr}"
    assert "PASS relsim" in r.stdout and "PASS opt-gate" in r.stdout, r.stdout
    assert "native-suite: 2/2 passed" in r.stdout, r.stdout

    r_bad = subprocess.run(
        leanexe.cmd("native-suite", "__nonexistent_suite__"),
        cwd=REPO,
        capture_output=True,
        text=True,
        timeout=60,
    )
    assert r_bad.returncode == 2, f"expected exit 2 on unmatched filter:\n{r_bad.stdout}\n{r_bad.stderr}"


def test_perf_redundant_barrier_notes_schema_and_non_tiered(tmp_path: Path):
    """`perf.redundant_barrier_notes` emits valid non-tiered `perf-redundant-barrier` notes
    with no `"tier"` field, round-trips via `perf.write`/`perf.load`, and renders in `perf.section`."""
    sites = [
        {
            "line": 42,
            "proved": True,
            "pc": 17,
            "threads": 32,
            "interval": 1,
            "obligations": 0,
            "seq": 3,
            "pid": 1001,
            "coverage": "threadgroup 0, all inputs",
            "src": "kernel.metal:18",
            "tier": "CONFIRMED",  # must NEVER leak into non-tiered perf notes!
        },
        {
            "line": 68,
            "proved": False,
            "threads": 32,
            "reason": "symbolic guard unproved",
        },
    ]
    rows = perf.redundant_barrier_notes("tile_copy_kernel", sites)
    assert len(rows) == 2

    first, second = rows
    assert first["kind"] == "perf-redundant-barrier"
    assert first["kernel"] == "tile_copy_kernel"
    assert first["quantity"] == {
        "line": 42,
        "proved": True,
        "pc": 17,
        "threads": 32,
        "interval": 1,
        "obligations": 0,
    }
    assert first["seq"] == 3
    assert first["pid"] == 1001
    assert first["coverage"] == "threadgroup 0, all inputs"
    assert first["extra"] == {"src": "kernel.metal:18"}
    assert "RedundantBarrier" in first["method"]
    assert "tier" not in first
    assert "tier" not in first["quantity"]
    assert "tier" not in first["extra"]

    assert second["kind"] == "perf-redundant-barrier"
    assert second["kernel"] == "tile_copy_kernel"
    assert second["quantity"] == {"line": 68, "proved": False, "threads": 32}
    assert second["extra"] == {"reason": "symbolic guard unproved"}
    assert "tier" not in second

    assert perf.redundant_barrier_notes("tile_copy_kernel", []) == []

    note_objs = [
        perf.PerfNote(
            kind=r["kind"],
            kernel=r["kernel"],
            quantity=r["quantity"],
            method=r["method"],
            seq=r.get("seq"),
            pid=r.get("pid", 0),
            coverage=r.get("coverage", ""),
            extra=r.get("extra", {}),
        )
        for r in rows
    ]
    rec = tmp_path / "sample.rec"
    out_path = perf.write(rec, note_objs, [], {"gpu": "Apple M4"})
    head, loaded = perf.load(out_path)
    assert head["schema"] == "airlean-perf"
    assert len(loaded) == 2
    assert [n.kind for n in loaded] == ["perf-redundant-barrier", "perf-redundant-barrier"]
    assert [n.quantity["proved"] for n in loaded] == [True, False]
    assert all("tier" not in n.to_dict() for n in loaded)

    lines = perf.section(loaded, [])
    text = "\n".join(lines)
    assert "redundant barrier:" in text
    assert "AIR line 42 (kernel.metal:18) [proved]" in text
    assert "AIR line 68 [candidate]" in text


def test_statements_audit_contains_trusted_closure_and_cited_theorems_checks():
    """Verify `lean/StatementsAudit.lean` implements the one-way `TrustedClosure` check
    and audits `AIRLean.Verdict.Trust.citedTheorems`."""
    text = (LEAN_DIR / "StatementsAudit.lean").read_text(encoding="utf-8")
    for required in (
        "def isCoreModule",
        "def isUntrustedRuntimeConst",
        "private partial def findUntrustedDep",
        "TrustedClosure",
        "AIRLean.Verdict.Trust.citedTheorems",
    ):
        assert required in text, f"missing {required!r} in StatementsAudit.lean"


def test_provecheck_source_enforces_asymmetric_empty_writes_and_vacuous_unknown():
    """Verify `lean/Cmd/ProveCheck.lean` enforces `asymmetricEmptyWrites` in both equiv paths
    and fails closed with `vacuous: unknown` unless `--allow-unproven-sat`."""
    text = (LEAN_DIR / "Cmd" / "ProveCheck.lean").read_text(encoding="utf-8")
    assert text.count("if s.asymmetricEmptyWrites && !sp.allowNoop then") == 2
    assert '"--allow-unproven-sat"' in text
    assert '("vacuous", Json.str "unknown")' in text
    assert "defaultExpDualSeeds" in text
    assert "dagPairToExpReal?" in text
    assert "schwartzZippelRefuteExpDualB" in text
