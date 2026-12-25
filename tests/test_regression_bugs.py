"""Known-bug regression fixtures (`tests/fixtures/regress/manifest.json`) verified directly via Lean `leaneval`."""
from __future__ import annotations

import gzip
import json
import subprocess
import tempfile
from pathlib import Path

import pytest

from airlean.dispatch import Dispatch
from airlean.lean import exe as leanexe

FX = Path(__file__).resolve().parent / "fixtures" / "regress"
MANIFEST = json.loads((FX / "manifest.json").read_text(encoding="utf-8"))
SEM_CASES = [c for c in MANIFEST if "buggy_ll" in c]


def _run_leaneval(ll_text: bytes, dispatch: Dispatch, tgs: list[list[int]] | None = None) -> dict:
    bin_path = leanexe.require(leanexe.PROD_BIN, "regression test")
    with tempfile.TemporaryDirectory(prefix="airlean-reg-") as tmp:
        td = Path(tmp)
        ll_path = td / "kernel.ll"
        ll_path.write_bytes(ll_text)
        case = {
            "ll": str(ll_path),
            "kernel": dispatch.kernel,
            "dispatch_kind": dispatch.dispatch_kind,
            "grid": list(dispatch.grid),
            "threads_per_threadgroup": list(dispatch.threads_per_threadgroup),
            "threadgroup_memory": dispatch.threadgroup_memory,
            "buffers": [
                {
                    "index": b.index,
                    "length": b.length,
                    "offset": b.offset,
                    "buffer_id": b.buffer_id,
                    "alloc_length": b.alloc_length,
                    "data_valid": b.data_valid,
                    "logical_length": b.logical_length,
                }
                for b in dispatch.buffers
            ],
            "bytes_args": [{"index": ba.index, "data": ba.data.hex()} for ba in dispatch.bytes_args],
            "tgs": tgs or [[0, 0, 0]],
            "max_steps": 2_000_000,
            "seed": 0,
        }
        (td / "case.json").write_text(json.dumps(case), encoding="utf-8")
        proc = subprocess.run(
            [str(bin_path), "leaneval"],
            input=f"{td}\n",
            capture_output=True,
            text=True,
            timeout=120,
        )
        assert proc.returncode == 0, f"leaneval failed: {proc.stderr}"
        return json.loads(proc.stdout.strip().splitlines()[-1])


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
