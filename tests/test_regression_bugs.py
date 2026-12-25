"""Known-bug regression fixture manifest (`tests/fixtures/regress/manifest.json`) integrity checks."""
from __future__ import annotations

import gzip
import json
from pathlib import Path

import pytest

from airlean.dispatch import Dispatch

FX = Path(__file__).resolve().parent / "fixtures" / "regress"
MANIFEST = json.loads((FX / "manifest.json").read_text(encoding="utf-8"))
SEM_CASES = [c for c in MANIFEST if "buggy_ll" in c]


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


@pytest.mark.parametrize("case", [pytest.param(c, id=c["id"]) for c in SEM_CASES])
def test_regression_fixture_manifest_integrity(case: dict) -> None:
    """Every committed known-bug regression fixture decompresses cleanly and parses as a valid Dispatch."""
    with gzip.open(FX / case["dispatch"], "rt", encoding="utf-8") as fh:
        ds = [Dispatch.from_json(line) for line in fh if line.strip()]
    assert len(ds) >= 1 and ds[0].kernel == case["kernel"]
    buggy_ll = gzip.decompress((FX / case["buggy_ll"]).read_bytes())
    assert b"define " in buggy_ll
    if "fixed_ll" in case:
        fixed_ll = gzip.decompress((FX / case["fixed_ll"]).read_bytes())
        assert b"define " in fixed_ll
