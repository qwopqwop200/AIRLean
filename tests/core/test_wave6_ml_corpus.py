"""Wave 6A (Item 2.12) + T1-10: Offline curated ML-kernel corpus regression, latency, and RSS suite.

Runs all 52 self-contained synthetic `.ll.gz` AIR kernels (14 MLX-style, 14 llama.cpp/ggml-style,
14 PyTorch MPS-style, 10 LLM/audit-style: 40 clean controls + 12 buggy kernels) through the
production Lean Stage B finder (`airlean.lean.stageb.run_dispatch`) with zero GPU and zero Metal
compiler dependency (works on ubuntu-latest and macOS).
"""
from __future__ import annotations

import gzip
import json
import re
import time
from collections import Counter
from pathlib import Path
from typing import Any

import numpy as np
import pytest

from airlean.dispatch import CONFIRMED, DEFINITE, KINDS, BufferBinding, Dispatch
from airlean.engine.telemetry import RunTelemetry, peak_rss_bytes
from airlean.lean import stageb as leanstageb

CORPUS_DIR = Path(__file__).resolve().parents[1] / "data" / "ml_kernel_corpus"
MANIFEST_PATH = CORPUS_DIR / "manifest.json"

_LOCAL_PATH_RE = re.compile(
    r"/Users/(?!Shared(?:/|$|\s)|runner(?:/|$|\s))[\w.-]+(?:/|\b)"
    r"|/home/[\w.-]+/"
    + r"|/priv"
    + r"ate/tmp/"
    + r"|/priv"
    + r"ate/var/folders/"
    + r"|/var/folders/[A-Za-z0-9_.-]+/"
)

_DTYPES: dict[str, Any] = {
    "f32": np.float32,
    "f16": np.float16,
    "i32": np.int32,
    "u32": np.uint32,
    "i8": np.int8,
    "u8": np.uint8,
}


def _load_manifest() -> dict[str, Any]:
    return json.loads(MANIFEST_PATH.read_text(encoding="utf-8"))


_MANIFEST = _load_manifest()
_CASES: list[dict[str, Any]] = list(_MANIFEST["cases"])


def _materialize_buffer(spec: dict[str, Any]) -> BufferBinding:
    dtype = np.dtype(_DTYPES[spec["dtype"]])
    length = int(spec["length"])
    assert length % dtype.itemsize == 0, f"buffer {spec['index']} length {length} not divisible by {dtype.itemsize}"
    count = length // dtype.itemsize
    fill = spec["fill"]
    if isinstance(fill, list):
        arr = np.asarray(fill, dtype=dtype)
        assert arr.size == count, f"buffer {spec['index']} fill len {arr.size} != {count}"
    elif fill == "arange":
        arr = np.arange(count, dtype=dtype)
    elif fill == "ramp":
        arr = ((np.arange(count, dtype=np.float32) + 1.0) * 0.25).astype(dtype)
    elif isinstance(fill, (int, float)):
        arr = np.full(count, fill, dtype=dtype)
    else:
        raise ValueError(f"unsupported buffer fill spec: {fill!r}")
    raw = arr.tobytes()
    assert len(raw) == length
    return BufferBinding(index=int(spec["index"]), length=length, data=raw, data_valid=True)


def _run_corpus_case(case: dict[str, Any], tmp_path: Path):
    gz_path = CORPUS_DIR / case["file"]
    ir_text = gzip.decompress(gz_path.read_bytes()).decode("utf-8")
    ll_path = tmp_path / f"{case['id']}.ll"
    ll_path.write_text(ir_text, encoding="utf-8")

    buffers = [_materialize_buffer(b) for b in case["buffers"]]
    tgmem = {str(k): int(v) for k, v in (case.get("tgmem") or {}).items()}
    dispatch = Dispatch(
        kernel=case["kernel"],
        dispatch_kind=case["dispatch_kind"],
        grid=tuple(int(x) for x in case["grid"]),
        threads_per_threadgroup=tuple(int(x) for x in case["threadgroup"]),
        threadgroup_memory=tgmem,
        buffers=buffers,
        origin=f"ml-corpus:{case['stack']}:{case['id']}",
    )
    return leanstageb.run_dispatch(str(ll_path), dispatch)


def _assert_case_verdict(case: dict[str, Any], res) -> None:
    assert res.unsupported is None, f"{case['id']}: unexpected unsupported={res.unsupported!r}"
    status = case["expected_status"]
    if status == "clean":
        bad = [(f.kind, f.tier, f.line, f.message) for f in res.findings if f.tier in (CONFIRMED, DEFINITE)]
        assert bad == [], f"{case['id']}: false positive CONFIRMED/DEFINITE findings: {bad}"
        assert res.findings == [], f"{case['id']}: unexpected findings on clean control: {res.findings}"
    elif status == "definite":
        expected_kind = case["expected_kind"]
        expected_rule = case.get("expected_rule")
        defs = [f for f in res.findings if f.tier == DEFINITE]
        assert defs, f"{case['id']}: expected DEFINITE {expected_kind!r}, got {res.findings}"
        matched = [
            f
            for f in defs
            if f.kind == expected_kind and (expected_rule is None or f.details.get("rule") == expected_rule)
        ]
        assert matched, (
            f"{case['id']}: expected DEFINITE kind={expected_kind!r} rule={expected_rule!r}, "
            f"got {[(f.kind, f.tier, f.details.get('rule'), f.message) for f in defs]}"
        )
    else:
        raise AssertionError(f"unknown expected_status {status!r}")


def test_ml_corpus_manifest_structure_and_hygiene():
    """All 52 cases exist across mlx/ggml/mps/llm (40 clean + 12 buggy), stay compact, and contain no local paths."""
    assert MANIFEST_PATH.is_file()
    manifest_text = MANIFEST_PATH.read_text(encoding="utf-8")
    assert _LOCAL_PATH_RE.search(manifest_text) is None, "machine-local path found in manifest.json"

    assert len(_CASES) == 52
    stack_counts = Counter(c["stack"] for c in _CASES)
    assert dict(stack_counts) == {"mlx": 14, "ggml": 14, "mps": 14, "llm": 10}
    status_counts = Counter(c["expected_status"] for c in _CASES)
    assert dict(status_counts) == {"clean": 40, "definite": 12}

    ids = [c["id"] for c in _CASES]
    assert len(set(ids)) == 52, "duplicate case IDs in manifest.json"

    gz_files = sorted(p.name for p in CORPUS_DIR.glob("*.ll.gz"))
    assert len(gz_files) == 52
    assert set(gz_files) == {c["file"] for c in _CASES}

    total_gz_bytes = 0
    for case in _CASES:
        gz_path = CORPUS_DIR / case["file"]
        assert gz_path.is_file(), f"missing corpus file {gz_path.name}"
        raw_gz = gz_path.read_bytes()
        assert 150 <= len(raw_gz) <= 2048, f"{gz_path.name} size {len(raw_gz)} out of expected compact range"
        total_gz_bytes += len(raw_gz)

        ir_text = gzip.decompress(raw_gz).decode("utf-8")
        assert _LOCAL_PATH_RE.search(ir_text) is None, f"machine-local path found in {gz_path.name}"
        assert f"@{case['kernel']}(" in ir_text, f"kernel @{case['kernel']} missing in {gz_path.name}"

        if case["expected_status"] == "clean":
            assert case["expected_kind"] is None
        else:
            assert case["expected_status"] == "definite"
            assert case["expected_kind"] in (KINDS | {"memcpy-overlap"})

    assert total_gz_bytes < 45_000, f"total .ll.gz corpus size {total_gz_bytes} exceeds 45 KB budget"


@pytest.mark.parametrize("case", _CASES, ids=lambda c: c["id"])
def test_ml_corpus_case(case: dict[str, Any], tmp_path: Path):
    """Every clean control produces zero findings; every buggy kernel produces its expected DEFINITE finding."""
    res = _run_corpus_case(case, tmp_path)
    _assert_case_verdict(case, res)


def test_ml_corpus_latency_and_rss_telemetry(tmp_path: Path):
    """Full 52-kernel offline sweep tracks per-case latency & peak RSS via RunTelemetry within budget."""
    telemetry = RunTelemetry(auto_gc=False)
    t0 = time.monotonic()

    for case in _CASES:
        with telemetry.stage(f"corpus:{case['id']}", gc_after=False):
            res = _run_corpus_case(case, tmp_path)
            _assert_case_verdict(case, res)

    telemetry.maybe_gc()
    total_wall_s = time.monotonic() - t0

    assert len(telemetry.stages) == 52
    assert all(rec.calls == 1 and rec.duration_ms >= 0.0 for rec in telemetry.stages.values())
    assert peak_rss_bytes() > 0
    assert telemetry.peak_rss > 0
    assert total_wall_s < 60.0, f"52-kernel offline corpus sweep took {total_wall_s:.2f}s (> 60s budget)"
