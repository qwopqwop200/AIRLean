"""Tests for the independent conformance corpus and WGSL->MSL translator (8-13 / L10)."""
from __future__ import annotations

import pytest

from airlean.fuzz import conformance


def test_wgsl_translator_invocation_with_fake_tint(tmp_path, monkeypatch):
    fake = tmp_path / "tint"
    fake.write_text("#!/bin/sh\n"
                    "out=''\n"
                    "while [ $# -gt 0 ]; do\n"
                    "  if [ \"$1\" = '-o' ]; then out=\"$2\"; shift 2; else shift; fi\n"
                    "done\n"
                    "printf 'kernel void k() {}\\n' > \"$out\"\n")
    fake.chmod(0o755)
    monkeypatch.setattr(conformance.shutil, "which", lambda name: str(fake) if name == "tint" else None)

    assert conformance.find_wgsl_translator() == ("tint", str(fake))
    msl = conformance.translate_wgsl_to_msl("@compute @workgroup_size(1) fn k() {}")
    assert "kernel void k()" in msl


def test_wgsl_translator_missing_raises_clear_error(monkeypatch):
    monkeypatch.setattr(conformance.shutil, "which", lambda _name: None)
    assert conformance.find_wgsl_translator() is None
    with pytest.raises(RuntimeError, match="no WGSL->MSL translator"):
        conformance.translate_wgsl_to_msl("@compute fn k() {}")


@pytest.mark.toolchain
@pytest.mark.lean
@pytest.mark.parametrize("case", conformance.CONFORMANCE_CASES, ids=lambda c: c.name)
def test_conformance_case_stageb_gpu_free(case, tmp_path):
    res = conformance.run_conformance_case(case, run_gpu=False, out_dir=tmp_path)
    assert res.ok, f"{case.name} failed (GPU-free Stage B): {res}"


@pytest.mark.gpu
@pytest.mark.parametrize("case", conformance.CONFORMANCE_CASES, ids=lambda c: c.name)
def test_conformance_case_matches_gpu_bit_for_bit(case, tmp_path):
    res = conformance.run_conformance_case(case, run_gpu=True, out_dir=tmp_path)
    assert res.ok, f"{case.name} failed: {res}"
