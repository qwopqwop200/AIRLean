"""What Python asks Lean of a kernel's AIR (verdictcheck `kernel`, `kernels`, `guard_site`,
lean/AIRLean/Verdict/AirInfo.lean) equals what it read of the Python parser's module before
(tests/air_info_ref.py): the arguments, function constants, externally initialised globals and
device store type of each kernel, the kernel names of a file, and the advisory guard's site at
each load and store of the kernel. Sources: the regression fixtures, the test-suite kernels and
the cached AIR."""
from __future__ import annotations

import gzip
import json
import random
from pathlib import Path

import air_info_ref as ref
import pytest
from test_lean_parse import _cached

from airlean import paths, verdict
from air_ref.parse import list_kernels, load_kernel

pytestmark = pytest.mark.lean
TESTS = Path(__file__).parent
REGRESS = TESTS / "fixtures" / "regress"


def disagreements(files: list, sites: int = 12, rnd=None) -> tuple:
    """(kernels compared, disagreements) over the kernels of `files`."""
    rnd = rnd or random.Random(0)
    reqs, want, n = [], [], 0
    for ll in files:
        names = list_kernels(str(ll))
        reqs.append({"op": "kernels", "ll": str(ll)})
        want.append({"kernels": names})
        for k in names:
            try:
                m = load_kernel(str(ll), k)
            except Exception:  # noqa: BLE001 - one the Python parser rejects: not compared
                continue
            n += 1
            reqs.append({"op": "kernel", "ll": str(ll), "kernel": k})
            want.append(ref.kernel_facts(m, k))
            lines = [i.line for b in m.functions[k].blocks for i in b.instrs if i.op in ("load", "store")]
            for line in rnd.sample(lines, min(sites, len(lines))):
                reqs.append({"op": "guard_site", "ll": str(ll), "kernel": k, "line": line})
                want.append({"site": ref.guard_site(m, k, line)})
    got = verdict.answers("the kernel facts", reqs)
    return n, [(r, w, g) for r, w, g in zip(reqs, want, got) if w != g]


def test_regression_kernels_agree(tmp_path):
    files = []
    for e in json.loads((REGRESS / "manifest.json").read_text()):
        for key in ("buggy_ll", "fixed_ll"):
            if e.get(key):
                ll = tmp_path / f"{e['id']}.{key}.ll"
                ll.write_bytes(gzip.decompress((REGRESS / e[key]).read_bytes()))
                files.append(ll)
    n, bad = disagreements(files)
    assert not bad, bad[:3]
    assert n > 10


@pytest.mark.toolchain
def test_suite_kernels_agree(tmp_path):
    from conftest import compile_test_kernel
    files = [compile_test_kernel(k, out_dir=tmp_path) for k in sorted((TESTS / "kernels").glob("*.metal"))]
    n, bad = disagreements(files)
    assert not bad, bad[:3]
    assert n > 50


@pytest.mark.corpus(paths.cache("jit"), paths.cache("metallib_ll"))
def test_cached_air_sample_agrees():
    """The kernels of every 20th cached module up to 30 MB."""
    n, bad = disagreements(list(_cached(20, 30)), sites=4)
    assert not bad, bad[:3]
    assert n > 100


def test_a_file_or_kernel_lean_cannot_read_is_said(tmp_path):
    (a,) = verdict.answers("x", [{"op": "kernel", "ll": str(tmp_path / "none.ll"), "kernel": "k"}])
    assert a["parsed"] is False and "cannot read" in a["reason"]
    ll = tmp_path / "m.ll"
    ll.write_text("define void @k() {\n  ret void\n}\n")
    (a,) = verdict.answers("x", [{"op": "kernel", "ll": str(ll), "kernel": "k"}])
    assert a == {"parsed": False, "reason": "k is not a kernel"}
