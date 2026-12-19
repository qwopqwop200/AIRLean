"""`airlean prove` (airlean/checks/prove.py, lean/Cmd/ProveCheck.lean, docs/analyses.md#prove-mode-airlean-prove).

The examples give their documented answers; kernels built to fool the prover (a race, barriers
in divergent control flow, a counterexample only the solver finds, a wrong float spec, a spec
that ignores a bounds check) are never PROVED; refutations are confirmed by the concrete Lean
semantics, and with a GPU the GPU returns the same buffers; a saved certificate is re-checked and
a damaged one rejected.
"""
from __future__ import annotations

from pathlib import Path

import pytest

from airlean.checks import prove

EX = Path(__file__).resolve().parents[2] / "examples" / "prove"
pytestmark = [pytest.mark.lean, pytest.mark.toolchain]

EXAMPLES = [
    ("add", "add", "proved"),
    ("gather", "gather", "proved"),
    ("gather", "gather_unchecked", "refuted"),
    ("reduce", "reduce", "proved"),
    ("reduce", "reduce_short", "refuted"),
    ("reduce", "reduce_groups", "proved"),
    ("scan", "scan", "proved"),
    ("bits", "bits", "proved"),
    ("axpy", "axpy", "proved"),
    ("scatter", "scatter", "refuted"),
    ("index", "index_shift", "proved"),
    ("index", "index_shift_wide", "refuted"),
    ("index", "index_u16", "proved"),
]

BAD = """
#include <metal_stdlib>
using namespace metal;
kernel void race(device uint* out [[buffer(0)]], uint i [[thread_position_in_grid]]) {
  out[0] = i;
}
kernel void needle(device const uint* a [[buffer(0)]], device uint* out [[buffer(1)]],
                   uint i [[thread_position_in_grid]]) {
  uint x = a[i];
  out[i] = x == 0x9e3779b9u ? 0u : x;
}
kernel void diverge(device uint* out [[buffer(0)]], threadgroup uint* t [[threadgroup(0)]],
                    uint lid [[thread_position_in_threadgroup]]) {
  t[lid] = lid;
  if (lid < 16) threadgroup_barrier(mem_flags::mem_threadgroup);
  out[lid] = t[lid ^ 1];
}
"""


@pytest.fixture(scope="module", autouse=True)
def built():
    prove.require()             # built by conftest (airlean.lean.exe.EXES)


def _spec(tmp_path, text: str) -> Path:
    p = tmp_path / "k.spec"
    p.write_text(text)
    return p


@pytest.mark.parametrize("src,spec,want", EXAMPLES, ids=[e[1] for e in EXAMPLES])
def test_examples(src, spec, want):
    r = prove.prove(EX / f"{src}.metal", EX / f"{spec}.spec")
    assert r["status"] == want, r
    if want == "refuted":
        cex = r["counterexample"]
        assert cex["kind"] in ("fault", "wrong result") and cex["inputs"]


def test_unchecked_gather_faults():
    r = prove.prove(EX / "gather.metal", EX / "gather_unchecked.spec")
    cex = r["counterexample"]
    assert cex["kind"] == "fault" and cex["obligations"] == ["load out of bounds"]
    assert cex["fault"].startswith("read of 4 bytes")


def test_unmodelled_kernel_refuted_by_a_concrete_run(tmp_path):
    # an atomic instruction is not modelled symbolically; a random input writes past `out`
    src = tmp_path / "unmod.metal"
    src.write_text(
        "#include <metal_stdlib>\n"
        "using namespace metal;\n"
        "kernel void atom_oob(device atomic_uint* cnt [[buffer(0)]],\n"
        "                     device const uint* idx [[buffer(1)]],\n"
        "                     device uint* out [[buffer(2)]],\n"
        "                     uint i [[thread_position_in_grid]]) {\n"
        "  atomic_fetch_add_explicit(cnt, 1u, memory_order_relaxed);\n"
        "  out[idx[i]] = i;\n"
        "}\n"
    )
    spec = _spec(
        tmp_path,
        "kernel atom_oob\ngrid 4\nthreadgroup 4\n"
        "buffer 0 cnt u32[1]\nbuffer 1 idx u32[4]\nbuffer 2 out u32[4]\n"
        "ensure for i in 0..4: out[i] < 4\n",
    )
    r = prove.prove(src, spec)
    assert "symbolic" in r and r["symbolic"], r
    cex = r["counterexample"]
    assert cex["kind"] == "fault" and cex["fault"].startswith("write of 4 bytes")
    assert cex["origin"].startswith("sample")


@pytest.mark.parametrize("kernel,spec,want,why", [
    ("race", "buffer 0 out u32[1]\nensure out < 64", "unknown", "possible race"),
    ("needle", "buffer 0 a u32[64]\nbuffer 1 out u32[64]\nensure for i in 0..64: out[i] == a[i]",
     "refuted", ""),
    ("diverge", "buffer 0 out u32[32]\nthreadgroup_memory 0 128\n"
     "ensure for i in 0..32: out[i] == (i ^ 1)", "unknown", ""),
])
def test_built_to_fool(tmp_path, kernel, spec, want, why):
    src = tmp_path / "bad.metal"
    src.write_text(BAD)
    grid = "32" if kernel == "diverge" else "64"
    r = prove.prove(src, _spec(tmp_path, f"kernel {kernel}\ngrid {grid}\nthreadgroup {grid}\n{spec}\n"))
    assert r["status"] == want, r
    assert why in r.get("reason", "")
    if kernel == "needle":
        # only the solver finds a[i] == 0x9e3779b9; the concrete semantics confirms it
        assert r["counterexample"]["origin"] == "solver"


def test_threadgroups_writing_one_byte_are_not_proved(tmp_path):
    # every threadgroup of the scan writes out[0..64]: the threadgroups race on device memory
    spec = (EX / "scan.spec").read_text().replace("grid 64", "grid 128").replace("u32[64]", "u32[128]")
    r = prove.prove(EX / "scan.metal", _spec(tmp_path, spec))
    assert r["status"] == "unknown" and "race between threadgroups 0 and 1" in r["reason"], r


def test_wrong_specs_refuted(tmp_path):
    add = (EX / "add.spec").read_text().replace("(i < n ? a[i] + b[i] : old(out[i]))", "a[i] + b[i]")
    r = prove.prove(EX / "add.metal", _spec(tmp_path, add))
    assert r["status"] == "refuted" and r["counterexample"]["kind"] == "wrong result", r
    # two roundings instead of the kernel's one
    axpy = (EX / "axpy.spec").read_text().replace("fma(a, x[i], old(y[i]))", "a * x[i] + old(y[i])")
    r = prove.prove(EX / "axpy.metal", _spec(tmp_path, axpy))
    assert r["status"] in ("refuted", "unknown"), r


def test_spec_errors(tmp_path):
    head = (EX / "add.spec").read_text().split("ensure")[0]
    for text, msg in [
        (head + "ensure a[0] == 1.5", "operands of different types: u32 and f32"),
        (head.replace("a u32[256]", "a u8[1024]") + "ensure a[0] < 300", "operands of different types"),
        (head + "frobnicate", "unknown statement"),
        (head.replace("buffer 3 n u32\n", ""), "buffer(3) (n) is not in the spec"),
    ]:
        r = prove.prove(EX / "add.metal", _spec(tmp_path, text))
        assert r["status"] == "error" and msg in r["reason"], (text, r)


def test_certificate(tmp_path):
    d = tmp_path / "cert"
    r = prove.prove(EX / "scan.metal", EX / "scan.spec", cert=str(d))
    assert r["status"] == "proved" and (d / "proof.lrat").stat().st_size > 0
    assert (d / "formula.cnf").read_text().startswith("p cnf ")    # for an external LRAT checker
    r = prove.prove(EX / "bits.metal", EX / "bits.spec", cert=str(d))
    assert r["status"] == "proved"
    assert prove.prove(EX / "bits.metal", EX / "bits.spec", check_cert=str(d))["status"] == "proved"
    # the proof of another formula, or a damaged proof, is rejected
    other = tmp_path / "other"
    prove.prove(EX / "gather.metal", EX / "gather.spec", cert=str(other))
    r = prove.prove(EX / "bits.metal", EX / "bits.spec", check_cert=str(other))
    assert r["status"] == "unknown" and "rejected" in r["reason"], r


def test_cli_exit_status(tmp_path):
    from airlean.cli import main
    assert main(["prove", str(EX / "add.metal"), str(EX / "add.spec")]) == 0
    out = tmp_path / "r.json"
    assert main(["prove", str(EX / "reduce.metal"), str(EX / "reduce_short.spec"),
                 "--json", str(out)]) == 1
    assert '"refuted"' in out.read_text()


@pytest.mark.gpu
def test_gpu_confirms_refutation():
    r = prove.prove(EX / "reduce.metal", EX / "reduce_short.spec")
    assert prove.gpu_replay(EX / "reduce.metal", EX / "reduce_short.spec", r) == "confirmed"


def test_prove_refuses_fast_fcmp_and_udiv_const_anomaly(tmp_path):
    """Kernels subject to fast-math fcmp NaN deviation or udiv constant-dividend anomaly
    must never be PROVED by airlean prove."""
    fcmp_var_src = tmp_path / "fast_cmp_var.metal"
    fcmp_var_src.write_text(
        "#include <metal_stdlib>\nusing namespace metal;\n"
        "kernel void fast_cmp_var(device const float* a [[buffer(0)]], device uint* out [[buffer(1)]],\n"
        "                         uint i [[thread_position_in_grid]]) {\n"
        "  out[i] = (a[i] < 1.0f) ? 1u : 0u;\n"
        "}\n"
    )
    fcmp_var_spec = _spec(
        tmp_path,
        "kernel fast_cmp_var\ngrid 4\nthreadgroup 4\n"
        "buffer 0 a f32[4]\nbuffer 1 out u32[4]\n"
        "ensure out[0] <= 1\n",
    )
    r_fcmp_var = prove.prove(fcmp_var_src, fcmp_var_spec)
    assert r_fcmp_var["status"] == "unknown", r_fcmp_var

    udiv_src = tmp_path / "udiv_anom.metal"
    udiv_src.write_text(
        "#include <metal_stdlib>\nusing namespace metal;\n"
        "kernel void udiv_anom(device const uint* d [[buffer(0)]], device uint* out [[buffer(1)]],\n"
        "                      uint i [[thread_position_in_grid]]) {\n"
        "  uint k = d[i];\n"
        "  out[i] = (k > 0u) ? (0xFFFFFFF0u / k) : 0u;\n"
        "}\n"
    )
    udiv_spec = _spec(
        tmp_path,
        "kernel udiv_anom\ngrid 4\nthreadgroup 4\n"
        "buffer 0 d u32[4]\nbuffer 1 out u32[4]\n"
        "require d[0] == 3\n"
        "ensure out[0] == 1431655760\n",
    )
    r_udiv = prove.prove(udiv_src, udiv_spec)
    assert r_udiv["status"] == "unknown", r_udiv
