"""Wave 3A / Audit-27 tests for `airlean prove` soundness hardening:
- P0-7: Fail-closed vacuous `require` (status == "unknown", non-zero exit, no cert written),
  `old(...)` rejected in `require`, empty-write `--equiv` guard (`allow_noop`),
  `A-PROVE-DISJOINT-BUFS` assumption emission, `weak_spec_warning` advisory check,
  and new optional spec statements (`alias`, `property ... identity`, `ensure_written`, `witness`).
- P0-10: Lean-side `manifest.json` SHA-256 verification directly in `proveCheck --check-cert`
  (bypassing Python) and strict rejection of missing slice `.lrat` files.
- T1-9: Signed dyadic float seeding and in-memory alpha-equivalent slice deduplication.
"""
from __future__ import annotations

import json
import shutil
import subprocess
from pathlib import Path

import pytest

from airlean.checks import prove
from airlean.lean import exe as leanexe

pytestmark = [pytest.mark.lean]

COPY_LL = """
define void @copy_u32(i32 addrspace(1)* %a, i32 addrspace(1)* %out) {
entry:
  %v = load i32, i32 addrspace(1)* %a, align 4
  store i32 %v, i32 addrspace(1)* %out, align 4
  ret void
}

!air.kernel = !{!0}
!0 = !{void (i32 addrspace(1)*, i32 addrspace(1)*)* @copy_u32, !1, !2}
!1 = !{}
!2 = !{!3, !4}
!3 = !{i32 0, !"air.buffer", !"air.location_index", i32 0, i32 1, !"air.read", !"air.address_space", i32 1, !"air.arg_type_size", i32 4, !"air.arg_type_align_size", i32 4}
!4 = !{i32 1, !"air.buffer", !"air.location_index", i32 1, i32 1, !"air.write", !"air.address_space", i32 1, !"air.arg_type_size", i32 4, !"air.arg_type_align_size", i32 4}
"""

NOOP_LL = """
define void @noop_k(i32 addrspace(1)* %a, i32 addrspace(1)* %out) {
entry:
  ret void
}

!air.kernel = !{!0}
!0 = !{void (i32 addrspace(1)*, i32 addrspace(1)*)* @noop_k, !1, !2}
!1 = !{}
!2 = !{!3, !4}
!3 = !{i32 0, !"air.buffer", !"air.location_index", i32 0, i32 1, !"air.read", !"air.address_space", i32 1, !"air.arg_type_size", i32 4, !"air.arg_type_align_size", i32 4}
!4 = !{i32 1, !"air.buffer", !"air.location_index", i32 1, i32 1, !"air.write", !"air.address_space", i32 1, !"air.arg_type_size", i32 4, !"air.arg_type_align_size", i32 4}
"""

ADD2_LL = """
define void @add_two(i32 addrspace(1)* %a, i32 addrspace(1)* %b, i32 addrspace(1)* %out) {
entry:
  %va = load i32, i32 addrspace(1)* %a, align 4
  %vb = load i32, i32 addrspace(1)* %b, align 4
  %s1 = add i32 %va, %vb
  %s2 = add i32 %s1, 1
  %s3 = sub i32 %s2, 1
  store i32 %s3, i32 addrspace(1)* %out, align 4
  ret void
}

!air.kernel = !{!0}
!0 = !{void (i32 addrspace(1)*, i32 addrspace(1)*, i32 addrspace(1)*)* @add_two, !1, !2}
!1 = !{}
!2 = !{!3, !4, !5}
!3 = !{i32 0, !"air.buffer", !"air.location_index", i32 0, i32 1, !"air.read", !"air.address_space", i32 1, !"air.arg_type_size", i32 4, !"air.arg_type_align_size", i32 4}
!4 = !{i32 1, !"air.buffer", !"air.location_index", i32 1, i32 1, !"air.read", !"air.address_space", i32 1, !"air.arg_type_size", i32 4, !"air.arg_type_align_size", i32 4}
!5 = !{i32 2, !"air.buffer", !"air.location_index", i32 2, i32 1, !"air.write", !"air.address_space", i32 1, !"air.arg_type_size", i32 4, !"air.arg_type_align_size", i32 4}
"""

ZERO_LL = """
define void @zero_k(i32 addrspace(1)* %out) {
entry:
  store i32 0, i32 addrspace(1)* %out, align 4
  ret void
}

!air.kernel = !{!0}
!0 = !{void (i32 addrspace(1)*)* @zero_k, !1, !2}
!1 = !{}
!2 = !{!3}
!3 = !{i32 0, !"air.buffer", !"air.location_index", i32 0, i32 1, !"air.write", !"air.address_space", i32 1, !"air.arg_type_size", i32 4, !"air.arg_type_align_size", i32 4}
"""


@pytest.fixture(scope="module", autouse=True)
def built():
    prove.require()


def _write(tmp_path: Path, name: str, text: str) -> Path:
    p = tmp_path / name
    p.write_text(text)
    return p


def _run_lean_prove_check(spec: Path, ll: Path, extra_args: list[str] | None = None) -> dict:
    """Invoke Lean `proveCheck` directly, bypassing Python's `prove.py` wrappers."""
    exe = prove.require()
    args = [
        exe,
        str(spec),
        str(ll),
        "--cadical",
        leanexe.cadical(),
        "--timeout",
        "30",
        "--samples",
        "4",
        "--seed",
        "1",
    ] + list(extra_args or [])
    proc = subprocess.run(args, capture_output=True, text=True, timeout=60, check=False)
    assert proc.returncode == 0, f"proveCheck exit {proc.returncode}: stdout={proc.stdout!r} stderr={proc.stderr!r}"
    return json.loads(proc.stdout)


def test_vacuous_require_fails_closed_no_cert(tmp_path: Path):
    """P0-7: Vacuous `require` fails closed with status=='unknown', non-zero CLI exit, no cert written."""
    from airlean.cli import main

    ll = _write(tmp_path, "copy.ll", COPY_LL)
    spec = _write(
        tmp_path,
        "vacuous.spec",
        "\n".join([
            "kernel copy_u32",
            "grid 1",
            "threadgroup 1",
            "buffer 0 a u32[1]",
            "buffer 1 out u32[1]",
            "require a[0] == 1",
            "require a[0] == 2",
            "ensure out[0] == 42",
        ]) + "\n",
    )
    cert_dir = tmp_path / "vac_cert"
    r = prove.prove(ll, spec, samples=8, cert=str(cert_dir), use_cache=False)
    assert r["status"] == "unknown", r
    assert r["vacuous"] is True, r
    assert "vacuous" in r.get("reason", "").lower(), r
    assert not cert_dir.exists(), "vacuous spec must not write --cert artifacts"

    rc = main(["prove", str(ll), str(spec), "--no-cache", "--cert", str(cert_dir)])
    assert rc != 0
    assert not cert_dir.exists()

    # Also fail closed in --equiv mode when requires is unsatisfiable.
    eq_cert = tmp_path / "vac_equiv_cert"
    r_eq = prove.prove_equiv(ll, ll, spec, samples=8, cert=str(eq_cert), use_cache=False)
    assert r_eq["status"] == "unknown", r_eq
    assert r_eq["vacuous"] is True, r_eq
    assert not eq_cert.exists()


def test_old_in_require_rejected(tmp_path: Path):
    """P0-7: `old(...)` inside `require` is rejected with a parse error."""
    ll = _write(tmp_path, "copy.ll", COPY_LL)
    spec = _write(
        tmp_path,
        "bad_old.spec",
        "\n".join([
            "kernel copy_u32",
            "grid 1",
            "threadgroup 1",
            "buffer 0 a u32[1]",
            "buffer 1 out u32[1]",
            "require old(a[0]) < 10",
            "ensure out[0] == a[0]",
        ]) + "\n",
    )
    r = prove.prove(ll, spec, use_cache=False)
    assert r["status"] == "error", r
    assert "old(...) is not allowed in require preconditions" in r["reason"], r


def test_empty_write_equiv_guard_and_allow_noop(tmp_path: Path):
    """P0-7: Empty-write `--equiv` fails closed unless `allow_noop` is declared."""
    ll = _write(tmp_path, "noop.ll", NOOP_LL)
    spec_no_flag = _write(
        tmp_path,
        "noop.spec",
        "\n".join([
            "kernel noop_k",
            "grid 1",
            "threadgroup 1",
            "buffer 0 a u32[1]",
            "buffer 1 out u32[1]",
        ]) + "\n",
    )
    r_blocked = prove.prove_equiv(ll, ll, spec_no_flag, use_cache=False)
    assert r_blocked["status"] == "unknown", r_blocked
    assert "zero writes" in r_blocked["reason"].lower(), r_blocked
    assert "allow_noop" in r_blocked["reason"], r_blocked

    spec_allow = _write(
        tmp_path,
        "noop_ok.spec",
        spec_no_flag.read_text() + "allow_noop\n",
    )
    r_ok = prove.prove_equiv(ll, ll, spec_allow, use_cache=False)
    assert r_ok["status"] == "proved", r_ok


def test_lean_direct_check_cert_manifest_and_missing_slice(tmp_path: Path):
    """P0-10: Lean `proveCheck --check-cert` independently verifies `manifest.json` SHA-256 digests
    and rejects tampered `spec_sha256`, `air_sha256`, or missing slice `.lrat` files even when
    invoked directly (bypassing Python's `_verify_cert_manifest`)."""
    ll = _write(tmp_path, "add2.ll", ADD2_LL)
    spec = _write(
        tmp_path,
        "add2.spec",
        "\n".join([
            "kernel add_two",
            "grid 1",
            "threadgroup 1",
            "buffer 0 a u32[1]",
            "buffer 1 b u32[1]",
            "buffer 2 out u32[1]",
            "require a[0] < 1000000",
            "require b[0] < 1000000",
            "ensure out[0] == a[0] + b[0]",
            "ensure out[0] >= a[0]",
        ]) + "\n",
    )

    # 1. Produce a valid sliced certificate with manifest.json via prove.prove.
    cert_sliced = tmp_path / "cert_sliced"
    r_gen = prove.prove(ll, spec, cert=str(cert_sliced), slice_goals=True, use_cache=False)
    assert r_gen["status"] == "proved", r_gen
    assert (cert_sliced / "manifest.json").is_file()
    assert (cert_sliced / "slices" / "0.lrat").is_file()

    # Direct Lean --check-cert passes on untampered cert.
    r_direct_ok = _run_lean_prove_check(spec, ll, ["--check-cert", str(cert_sliced)])
    assert r_direct_ok["status"] == "proved", r_direct_ok

    # 2. Tamper `spec_sha256` inside manifest.json -> Lean rejects directly!
    t_spec = tmp_path / "cert_tamper_spec"
    shutil.copytree(cert_sliced, t_spec)
    m = json.loads((t_spec / "manifest.json").read_text())
    m["spec_sha256"] = "0" * 64
    (t_spec / "manifest.json").write_text(json.dumps(m))
    r_bad_spec = _run_lean_prove_check(spec, ll, ["--check-cert", str(t_spec)])
    assert r_bad_spec["status"] == "error", r_bad_spec
    assert "spec_sha256" in r_bad_spec["reason"], r_bad_spec

    # 3. Tamper `air_sha256` inside manifest.json -> Lean rejects directly!
    t_air = tmp_path / "cert_tamper_air"
    shutil.copytree(cert_sliced, t_air)
    m = json.loads((t_air / "manifest.json").read_text())
    m["air_sha256"] = "f" * 64
    (t_air / "manifest.json").write_text(json.dumps(m))
    r_bad_air = _run_lean_prove_check(spec, ll, ["--check-cert", str(t_air)])
    assert r_bad_air["status"] == "error", r_bad_air
    assert "air_sha256" in r_bad_air["reason"], r_bad_air

    # 4. Delete a slice `.lrat` file (with manifest present) -> Lean rejects directly!
    t_miss_man = tmp_path / "cert_missing_slice_man"
    shutil.copytree(cert_sliced, t_miss_man)
    (t_miss_man / "slices" / "0.lrat").unlink()
    r_miss_man = _run_lean_prove_check(spec, ll, ["--check-cert", str(t_miss_man)])
    assert r_miss_man["status"] == "error", r_miss_man
    assert "missing artifact" in r_miss_man["reason"].lower() or "missing slice" in r_miss_man["reason"].lower(), (
        r_miss_man
    )

    # 5. Legacy cert dir (no manifest.json): valid slices still pass, missing slice `.lrat` fails closed!
    legacy_ok = tmp_path / "cert_legacy_ok"
    shutil.copytree(cert_sliced, legacy_ok)
    (legacy_ok / "manifest.json").unlink()
    r_leg_ok = _run_lean_prove_check(spec, ll, ["--check-cert", str(legacy_ok)])
    assert r_leg_ok["status"] == "proved", r_leg_ok

    (legacy_ok / "slices" / "0.lrat").unlink()
    r_leg_miss = _run_lean_prove_check(spec, ll, ["--check-cert", str(legacy_ok)])
    assert r_leg_miss["status"] == "error", r_leg_miss
    assert "missing slice" in r_leg_miss["reason"].lower(), r_leg_miss


def test_disjoint_bufs_assumption_and_optional_spec_directives(tmp_path: Path):
    """P0-7: `A-PROVE-DISJOINT-BUFS` emitted for multi-buffer unaliased specs, omitted for
    aliased or single-buffer specs; `property ... identity`, `ensure_written`, `witness`,
    and advisory `weak_spec_warning` behave as expected."""
    ll_copy = _write(tmp_path, "copy.ll", COPY_LL)
    ll_zero = _write(tmp_path, "zero.ll", ZERO_LL)

    # Multi-buffer unaliased spec emits A-PROVE-DISJOINT-BUFS.
    spec_multi = _write(
        tmp_path,
        "multi.spec",
        "\n".join([
            "kernel copy_u32",
            "grid 1",
            "threadgroup 1",
            "buffer 0 a u32[1]",
            "buffer 1 out u32[1]",
            "property a identity",
            "ensure_written out[0..1]",
            "witness a[0] = 7",
            "ensure out[0] == a[0]",
        ]) + "\n",
    )
    r_multi = prove.prove(ll_copy, spec_multi, use_cache=False)
    assert r_multi["status"] == "proved", r_multi
    assert r_multi.get("assumptions") == ["A-PROVE-DISJOINT-BUFS"], r_multi
    assert "weak_spec_warning" not in r_multi, r_multi

    # Multi-buffer spec with an aliased view still has 2 distinct backing buffers (`a`, `out`),
    # so A-PROVE-DISJOINT-BUFS is still emitted.
    spec_alias = _write(
        tmp_path,
        "aliased.spec",
        "\n".join([
            "kernel copy_u32",
            "grid 1",
            "threadgroup 1",
            "buffer 0 a u32[1]",
            "buffer 1 out u32[1]",
            "alias out_view = out + 0",
            "ensure out[0] == a[0]",
        ]) + "\n",
    )
    r_alias = prove.prove(ll_copy, spec_alias, use_cache=False)
    assert r_alias["status"] == "proved", r_alias
    assert r_alias.get("assumptions") == ["A-PROVE-DISJOINT-BUFS"], r_alias

    # Single-buffer spec omits A-PROVE-DISJOINT-BUFS, and constant-zero ensure gets advisory warning.
    spec_weak = _write(
        tmp_path,
        "weak.spec",
        "\n".join([
            "kernel zero_k",
            "grid 1",
            "threadgroup 1",
            "buffer 0 out u32[1]",
            "ensure out[0] == 0",
        ]) + "\n",
    )
    r_weak = prove.prove(ll_zero, spec_weak, use_cache=False)
    assert r_weak["status"] == "proved", r_weak
    assert "assumptions" not in r_weak, r_weak
    assert "weak_spec_warning" in r_weak, r_weak

    # `ensure_written` fails closed when the kernel does not write the declared range.
    ll_noop = _write(tmp_path, "noop.ll", NOOP_LL)
    spec_unwritten = _write(
        tmp_path,
        "unwritten.spec",
        "\n".join([
            "kernel noop_k",
            "grid 1",
            "threadgroup 1",
            "buffer 0 a u32[1]",
            "buffer 1 out u32[1]",
            "ensure_written out[0..1]",
            "ensure out[0] == old(out[0])",
        ]) + "\n",
    )
    r_unw = prove.prove(ll_noop, spec_unwritten, use_cache=False)
    assert r_unw["status"] == "unknown", r_unw
    assert "ensure_written" in r_unw["reason"], r_unw


def test_dyadic_float_refutation_and_slice_dedup(tmp_path: Path):
    """T1-9: Signed dyadic float seeding refutes fractional float bugs quickly, and alpha-equivalent
    slice dedup proves multi-element specs with identical per-element sub-DAGs cleanly."""
    # 1. Fractional float bug: only fails when `x` is fractional (not an integer)!
    src_frac = _write(
        tmp_path,
        "frac_bug.metal",
        """
#include <metal_stdlib>
using namespace metal;
kernel void frac_bug(device const float* x [[buffer(0)]], device float* out [[buffer(1)]]) {
  out[0] = trunc(x[0]);
}
""",
    )
    spec_frac = _write(
        tmp_path,
        "frac_bug.spec",
        "\n".join([
            "kernel frac_bug",
            "grid 1",
            "threadgroup 1",
            "buffer 0 x f32[1]",
            "buffer 1 out f32[1]",
            "require x[0] >= -1.0 && x[0] <= 1.0",
            "ensure out[0] == x[0]",
        ]) + "\n",
    )
    r_frac = prove.prove(src_frac, spec_frac, samples=8, use_cache=False)
    assert r_frac["status"] == "refuted", r_frac
    assert r_frac["counterexample"]["origin"].startswith("sample"), r_frac

    # 2. Multi-element vector kernel with 8 alpha-equivalent output slices.
    src_vec = _write(
        tmp_path,
        "vec_add.metal",
        """
#include <metal_stdlib>
using namespace metal;
kernel void vec_add(
    device const uint* a [[buffer(0)]],
    device const uint* b [[buffer(1)]],
    device uint* out [[buffer(2)]],
    uint tid [[thread_position_in_grid]]) {
  out[tid] = a[tid] + b[tid];
}
""",
    )
    spec_vec = _write(
        tmp_path,
        "vec_add.spec",
        "\n".join([
            "kernel vec_add",
            "grid 8",
            "threadgroup 8",
            "buffer 0 a u32[8]",
            "buffer 1 b u32[8]",
            "buffer 2 out u32[8]",
            *[f"ensure out[{i}] == a[{i}] + b[{i}]" for i in range(8)],
        ]) + "\n",
    )
    cert_vec = tmp_path / "cert_vec"
    r_vec = prove.prove(src_vec, spec_vec, slice_goals=True, cert=str(cert_vec), use_cache=False)
    assert r_vec["status"] == "proved", r_vec
    assert r_vec["mode"] == "sliced", r_vec
    r_vec_chk = prove.prove(src_vec, spec_vec, slice_goals=True, check_cert=str(cert_vec), use_cache=False)
    assert r_vec_chk["status"] == "proved", r_vec_chk
