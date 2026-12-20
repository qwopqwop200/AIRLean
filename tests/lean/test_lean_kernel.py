"""What Lean parses of one kernel (lean/AIRLean/IR/Kernel.lean, `parseKernel`) against what it was
given before: the AIR trimmed to the kernel by Python (tests/trim_ref.py, `trim_air` with the
functions `load_kernel` reaches) and parsed whole (`parseModule`).

`airparse --kernel` prints the canonical text (lean/AIRLean/IR/Dump.lean) of `parseKernel`'s
module; `airparse` that of the trimmed text's. They must be equal but for the metadata lines and
attribute groups (parseKernel keeps the module's, which no evaluator reads) and the declarations
nothing in the module names (the trimmed text keeps those metadata names). A kernel is rejected by
both or by neither (`load_kernel` rejects it, or Lean rejects the trimmed text), and Lean's
`ptrtointConst` is the finder's former test of the trimmed text (`ptrtoint (` in it). Sources:
hand-written modules, the regression fixtures, the test-suite kernels and the cached AIR."""
from __future__ import annotations

import gzip
import json
import random
import re
import subprocess
from pathlib import Path

import pytest
from air_ref.ast import Unsupported
from air_ref.parse import list_kernels, load_kernel
from conftest import lean_bin
from test_lean_parse import _cached
from trim_ref import trim_air

from airlean import paths

pytestmark = pytest.mark.lean
TESTS = Path(__file__).parents[1]
KERNELS = TESTS / "kernels"
REGRESS = TESTS / "fixtures" / "regress"


@pytest.fixture(scope="module")
def airparse() -> Path:
    return lean_bin("airparse") / "airparse"


def _dumps(exe: Path, lines: list, kernel: bool) -> dict:
    """airparse's output per input line: the dump's lines, or ["error ..."]."""
    r = subprocess.run([str(exe)] + (["--kernel"] if kernel else []), capture_output=True,
                       text=True, input="".join(f"{x}\n" for x in lines), timeout=1800)
    assert r.returncode == 0, r.stderr[-2000:]
    out, cur = {}, None
    for line in r.stdout.splitlines():
        if line == "== end":
            cur = None
        elif cur is None and line.startswith("== "):
            cur = out[line[3:]] = []
        else:
            cur.append(line)
    return out


def _entries(dump: list) -> list:
    """The dump as entries: a function with its indented lines, or one other line."""
    out = []
    for line in dump:
        if line.startswith("  ") and out and out[-1][0].startswith(("define @", "declare @")):
            out[-1].append(line)
        else:
            out.append([line])
    return out


def _kept(dump: list) -> list:
    """The dump without metadata lines, attribute groups and declarations nothing names."""
    es = [e for e in _entries(dump) if not e[0].startswith(("md ", "attributes "))]
    text = "\n".join(x for e in es if not e[0].startswith("declare @") for x in e)
    return [x for e in es if not e[0].startswith("declare @")
            or re.search(re.escape(e[0].split()[1]) + r"(?![-\w$.])", text) for x in e]


def disagreements(exe: Path, jobs: list, tmp: Path) -> tuple[int, list]:
    """(kernels both parsed, disagreements) over `jobs`, (AIR file, kernel) pairs."""
    trimmed, texts = {}, {}
    for k, (ll, kernel) in enumerate(jobs):
        try:
            m = load_kernel(str(ll), kernel, use_cache=False)
        except (Unsupported, KeyError):
            continue
        text = texts.setdefault(ll, Path(ll).read_text())
        t = tmp / f"t{k}.ll"
        t.write_text(trim_air(text, kernel, set(m.functions) | set(m.static_inits or ())))
        trimmed[k] = t
    lean = _dumps(exe, [f"{ll}\t{kernel}" for ll, kernel in jobs], True)
    whole = _dumps(exe, [str(t) for t in trimmed.values()], False)
    n, bad = 0, []
    for k, (ll, kernel) in enumerate(jobs):
        got = lean[f"{ll}\t{kernel}"]
        want = whole[str(trimmed[k])] if k in trimmed else ["error (load_kernel)"]
        if got[0].startswith("error") or want[0].startswith("error"):
            if got[0].startswith("error") != want[0].startswith("error"):
                bad.append((ll, kernel, f"lean {got[0][:120]} | trimmed {want[0][:120]}"))
            continue
        n += 1
        *got, ptr = got
        if ptr != f"ptrtoint_const {str('ptrtoint (' in trimmed[k].read_text()).lower()}":
            bad.append((ll, kernel, ptr))
        got, want = _kept(got), _kept(want)
        if got != want:
            i = next((i for i, (a, b) in enumerate(zip(got, want)) if a != b), min(len(got), len(want)))
            bad.append((ll, kernel, f"line {i}: lean {got[i:i + 1]} trimmed {want[i:i + 1]}"))
    return n, bad


HEAD = """target datalayout = "e-p:64:64:64-i1:8:8-i8:8:8-i16:16:16-i32:32:32-i64:64:64"
target triple = "air64-apple-macosx14.0.0"

@g = internal addrspace(2) constant i32 ptrtoint (void ()* @other to i32)
@llvm.global_ctors = appending global [1 x { i32, void ()*, i8* }] [{ i32, void ()*, i8* } { i32 65535, void ()* @ctor, i8* null }]

define internal void @ctor() {
  ret void
}

define void @helper(i32 addrspace(1)* %p) {
  store i32 1, i32 addrspace(1)* %p, align 4
  ret void
}

define void @other() {
  %x = atomicrmw add i32* null, i32 1 syncscope("agent") seq_cst
  ret void
}

define void @k(i32 addrspace(1)* %out) {
  call void @helper(i32 addrspace(1)* %out)
  ret void
}

define void @k2(i32 addrspace(1)* %out) {
  call void @other()
  ret void
}

!air.kernel = !{!0, !3}
!0 = !{void (i32 addrspace(1)*)* @k, !1, !2}
!1 = !{}
!2 = !{}
!3 = !{void (i32 addrspace(1)*)* @k2, !1, !2}
"""


def test_only_what_the_kernel_reaches_is_parsed(airparse, tmp_path):
    """A construct the parser rejects in a function the kernel does not reach does not stop it;
    the callee and the global constructor are parsed with their bodies; a function a global names
    stays a declaration; the other kernel's node is not read."""
    ll = tmp_path / "m.ll"
    ll.write_text(HEAD)
    d_full = _dumps(airparse, [str(ll)], False)
    assert d_full[str(ll)][0].startswith("error") and "syncscope" in d_full[str(ll)][0]
    d_bad = _dumps(airparse, [str(ll)], True)
    assert d_bad[str(ll)][0].startswith("error") and "PATH<TAB>KERNEL" in d_bad[str(ll)][0]
    d = _dumps(airparse, [f"{ll}\tk", f"{ll}\tk2", f"{ll}\tnone"], True)
    k = d[f"{ll}\tk"]
    assert [x.split(" line ")[0] for x in k if x.startswith(("define", "declare"))] == [
        "define @ctor void", "define @helper void", "declare @other void", "define @k void"]
    assert [x for x in k if x.startswith("kernel ")] == ["kernel @k mwg none"]
    assert "static_inits [ctor]" in k and k[-1] == "ptrtoint_const true"
    assert d[f"{ll}\tk2"][0].startswith("error") and "syncscope" in d[f"{ll}\tk2"][0]
    assert d[f"{ll}\tnone"] == ["error 0: reference to undefined global @none"]


def test_a_name_nothing_defines_is_an_error(airparse, tmp_path):
    ll = tmp_path / "m.ll"
    ll.write_text(HEAD.replace("call void @helper(", "call void @nowhere("))
    (got,) = _dumps(airparse, [f"{ll}\tk"], True).values()
    assert got == ["error 0: reference to undefined global @nowhere"]


def test_regression_kernels_agree(airparse, tmp_path):
    jobs = []
    for e in json.loads((REGRESS / "manifest.json").read_text()):
        for key in ("buggy_ll", "fixed_ll"):
            if e.get(key):
                ll = tmp_path / f"{e['id']}.{key}.ll"
                ll.write_bytes(gzip.decompress((REGRESS / e[key]).read_bytes()))
                jobs += [(ll, k) for k in list_kernels(str(ll))]
    n, bad = disagreements(airparse, jobs, tmp_path)
    assert not bad, bad[:10]
    assert n == len(jobs) > 10


@pytest.mark.toolchain
def test_suite_kernels_agree(airparse, tmp_path):
    from conftest import compile_test_kernel
    files = [compile_test_kernel(k, out_dir=tmp_path) for k in sorted(KERNELS.glob("*.metal"))]
    jobs = [(ll, k) for ll in files for k in list_kernels(str(ll))]
    n, bad = disagreements(airparse, jobs, tmp_path)
    assert not bad, bad[:10]
    assert n == len(jobs) > 50


@pytest.mark.corpus(paths.cache("jit"), paths.cache("metallib_ll"))
def test_cached_air_sample_agrees(airparse, tmp_path):
    """Two kernels of every 20th cached module up to 30 MB (recorded sources, metallibs, the MLX
    corpus)."""
    rnd = random.Random(0)
    jobs = [(ll, k) for ll in _cached(20, 30) for ks in [list_kernels(str(ll))]
            for k in rnd.sample(ks, min(2, len(ks)))]
    n, bad = disagreements(airparse, jobs, tmp_path)
    assert not bad, bad[:10]
    assert n > 100
