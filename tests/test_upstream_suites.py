"""Tests for upstream test suite recipes and starter baselines (`scripts/upstream_suite.py`)."""
from __future__ import annotations

import json
from pathlib import Path

import pytest

from airlean.diff import load_findings_doc
from airlean.paths import ggml_src
from scripts import upstream_suite

REPO = Path(__file__).resolve().parents[1]


@pytest.mark.parametrize("suite", upstream_suite.SUITES)
def test_starter_baselines_match_findings_v1_schema(suite: str):
    jsonschema = pytest.importorskip("jsonschema")
    schema = json.loads((REPO / "docs" / "schema" / "findings-v1.json").read_text(encoding="utf-8"))
    base = upstream_suite.DEFAULT_BASELINES[suite]
    assert base.is_file()
    doc = load_findings_doc(base)
    jsonschema.validate(doc, schema)


@pytest.mark.parametrize("suite", upstream_suite.SUITES)
def test_upstream_suite_dry_run_commands(suite: str, capsys):
    rc = upstream_suite.main(["--suite", suite, "--dry-run"])
    assert rc == 0
    out = capsys.readouterr().out
    assert "airlean check --json" in out
    assert "--new-since" in out
    assert "airlean diff" in out


@pytest.mark.gpu
def test_upstream_suite_llama_tbo_live_with_baseline(tmp_path: Path):
    bdir = ggml_src() / "build" / "bin"
    if not (bdir / "test-backend-ops").is_file():
        pytest.skip("local llama.cpp test-backend-ops not built")
    out_json = tmp_path / "tbo.json"
    diff_json = tmp_path / "tbo-diff.json"
    rc = upstream_suite.main([
        "--suite", "llama-tbo",
        "--bin", str(bdir),
        "--ops", "GROUP_NORM",
        "--out-json", str(out_json),
        "--diff-json", str(diff_json),
        "--sem-time-limit", "10",
        "--max-per-kernel", "1",
    ])
    assert rc == 0
    assert out_json.is_file() and diff_json.is_file()
    d = json.loads(diff_json.read_text(encoding="utf-8"))
    assert d["schema"] == "airlean-diff"
    assert d["summary"]["added"] == 0
