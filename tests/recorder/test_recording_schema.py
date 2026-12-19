"""Cross-check docs/schema/recording-v2.json against airlean/record/validate.py and format 2.x corpus."""
from __future__ import annotations

import json
from pathlib import Path

import jsonschema
import pytest

from airlean.paths import REPO
from airlean.record import validate

SCHEMA_PATH = REPO / "docs" / "schema" / "recording-v2.json"
SCHEMA = json.loads(SCHEMA_PATH.read_text())


def _validator(defn: str) -> jsonschema.Draft202012Validator:
    sub = {"$schema": SCHEMA["$schema"], "$defs": SCHEMA["$defs"], "$ref": f"#/$defs/{defn}"}
    return jsonschema.Draft202012Validator(sub)


def test_recording_schema_is_valid_draft_2020_12():
    jsonschema.Draft202012Validator.check_schema(SCHEMA)


def test_meta_schema_matches_validate_meta_table():
    """Every phase and required field in validate._META is covered by $defs.meta_line."""
    branches = {}
    for item in SCHEMA["$defs"]["meta_line"]["allOf"]:
        phase = item["if"]["properties"]["phase"]["const"]
        branches[phase] = item["then"]

    assert set(branches) == set(validate._META)
    for phase, spec in validate._META.items():
        then = branches[phase]
        schema_req = set(then.get("required", ()))
        val_req = {k for k, (_, req) in spec.items() if req}
        assert schema_req == val_req, f"required fields differ for meta phase {phase!r}"
        schema_props = set(then.get("properties", ()))
        assert set(spec) <= schema_props, f"missing properties for meta phase {phase!r}"


def test_all_format_2x_corpus_lines_validate_against_schema(tmp_path: Path):
    """Every line of every committed format 2.x recording validates against both schema and validate.py."""
    import gzip
    import shutil

    v_disp = _validator("dispatch_line")
    v_meta = _validator("meta_line")
    v_ev = _validator("event_line")
    v_gpu = _validator("gpu_line")
    v_after = _validator("after_line")

    dirs = sorted((REPO / "tests" / "fixtures" / "formats").glob("v2.*"))
    assert dirs, "expected format 2.x corpus directories"
    total_lines = 0
    for d in dirs:
        work = tmp_path / d.name
        shutil.copytree(d, work)
        rec = work / "r.jsonl"
        gz = work / "r.jsonl.gz"
        if not rec.exists() and gz.exists():
            with gzip.open(gz, "rb") as src, rec.open("wb") as dst:
                shutil.copyfileobj(src, dst)
        assert rec.exists(), f"missing {rec}"
        rep = validate.validate(rec)
        assert rep.n_problems == 0, f"{d.name}: {rep.problems}"

        for suffix, validator in (
            ("", v_disp),
            (".meta.jsonl", v_meta),
            (".events.jsonl", v_ev),
            (".gpu.jsonl", v_gpu),
            (".after.jsonl", v_after),
        ):
            p = Path(str(rec) + suffix)
            if not p.exists():
                continue
            for no, raw in enumerate(p.read_text().splitlines(), 1):
                if not raw.strip():
                    continue
                obj = json.loads(raw)
                errs = list(validator.iter_errors(obj))
                assert not errs, f"{d.name}/{p.name}:{no} failed schema: {errs[0].message}"
                total_lines += 1
    assert total_lines >= 50


@pytest.mark.parametrize("bad_dispatch", [
    {"kernel": ""},
    {"kernel": "k", "library_kind": "bogus"},
    {"kernel": "k", "dispatch_kind": "warp"},
    {"kernel": "k", "grid": [1, 2]},
    {"kernel": "k", "source": "a", "source_blob": "0" * 32},
    {"kernel": "k", "source_blob": "not-a-blob-id"},
    {"kernel": "k", "buffers": [{"index": 0, "length": -1}]},
    {"kernel": "k", "bytes_args": [{"index": 0, "data": "not base64!"}]},
    {"kernel": "k", "threadgroup_memory": {"abc": 16}},
])
def test_bad_dispatch_rejected_by_both_schema_and_validate(bad_dispatch):
    v_disp = _validator("dispatch_line")
    schema_errs = list(v_disp.iter_errors(bad_dispatch))
    val_probs, _ = validate.dispatch_problems(bad_dispatch, blob_len=lambda _: 10)
    assert schema_errs, f"schema accepted bad dispatch: {bad_dispatch}"
    assert val_probs, f"validate.py accepted bad dispatch: {bad_dispatch}"


@pytest.mark.parametrize("bad_meta", [
    {"phase": "crashed"},
    {"phase": "library", "path": "a.metallib", "size": 10, "sha256": "xyz"},
    {"phase": "invalid", "seq": 0},
    {"phase": "mark", "label": "x"},
    {"phase": "extent", "buffer": "0x1", "nbytes": 16, "seq_lo": 0},
    {"phase": "build-failed", "kind": "library"},
    {"phase": "program-exit"},
    {"phase": "note"},
])
def test_bad_meta_rejected_by_both_schema_and_validate(tmp_path: Path, bad_meta):
    v_meta = _validator("meta_line")
    assert list(v_meta.iter_errors(bad_meta)), f"schema accepted bad meta: {bad_meta}"
    rec = tmp_path / "r.jsonl"
    rec.write_text("")
    Path(str(rec) + ".meta.jsonl").write_text(json.dumps(bad_meta) + "\n")
    rep = validate.Report()
    validate._meta(rec, rep, [])
    assert rep.n_problems > 0, f"validate.py accepted bad meta: {bad_meta}"
