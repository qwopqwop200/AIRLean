"""What Python asks Lean of a kernel's AIR (verdictcheck `kernel`, `kernels`, `guard_site`,
lean/AIRLean/Verdict/AirInfo.lean), pinned to frozen Lean answers in
tests/fixtures/lean_answers/air_info.json (E11)."""
from __future__ import annotations

import gzip
import json
from pathlib import Path

import pytest

from airlean import verdict

pytestmark = pytest.mark.lean
TESTS = Path(__file__).parents[1]
REGRESS = TESTS / "fixtures" / "regress"
FROZEN = json.loads((TESTS / "fixtures" / "lean_answers" / "air_info.json").read_text())


def test_regression_kernels_match_frozen_lean_answers(tmp_path):
    n = 0
    for e in json.loads((REGRESS / "manifest.json").read_text()):
        for key in ("buggy_ll", "fixed_ll"):
            if not e.get(key):
                continue
            name = f"{e['id']}.{key}"
            ll = tmp_path / f"{name}.ll"
            ll.write_bytes(gzip.decompress((REGRESS / e[key]).read_bytes()))
            want = FROZEN[name]
            (k_ans,) = verdict.answers("kernels", [{"op": "kernels", "ll": str(ll)}])
            assert k_ans["kernels"] == want["kernels"], name
            reqs = [{"op": "kernel", "ll": str(ll), "kernel": k} for k in want["kernels"]]
            got = dict(zip(want["kernels"], verdict.answers("kernel facts", reqs)))
            assert got == want["facts"], name
            n += len(want["kernels"])
    assert n > 10


@pytest.mark.toolchain
def test_suite_kernels_parse_cleanly(tmp_path):
    from conftest import compile_test_kernel
    files = [compile_test_kernel(k, out_dir=tmp_path) for k in sorted((TESTS / "kernels").glob("*.metal"))]
    k_res = verdict.answers("kernels", [{"op": "kernels", "ll": str(ll)} for ll in files])
    reqs = [{"op": "kernel", "ll": str(ll), "kernel": k}
            for ll, ans in zip(files, k_res) for k in ans["kernels"]]
    assert len(reqs) > 50
    facts = verdict.answers("kernel facts", reqs)
    assert all(f.get("parsed") is True for f in facts)


def test_a_file_or_kernel_lean_cannot_read_is_said(tmp_path):
    (a,) = verdict.answers("x", [{"op": "kernel", "ll": str(tmp_path / "none.ll"), "kernel": "k"}])
    assert a["parsed"] is False and "cannot read" in a["reason"]
    ll = tmp_path / "m.ll"
    ll.write_text("define void @k() {\n  ret void\n}\n")
    (a,) = verdict.answers("x", [{"op": "kernel", "ll": str(ll), "kernel": "k"}])
    assert a == {"parsed": False, "reason": "k is not a kernel"}
