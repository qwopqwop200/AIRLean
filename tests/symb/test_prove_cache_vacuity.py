"""Tests for PR-06 `airlean prove` improvements:
- `.imm 1` short-circuit after `Prog.simp`
- `samples_passed_req` & `¬requires` vacuity check
- Untrusted SHA-256 LRAT slice cache (`--no-cache`, cache hit, corrupted cache rejection)
- `scripts/prove_mutants.py --list` anchor integrity
"""
from __future__ import annotations

import subprocess
import sys
from pathlib import Path

import pytest

from airlean import paths
from airlean.checks import prove

EX = Path(__file__).resolve().parents[2] / "examples" / "prove"
REPO = Path(__file__).resolve().parents[2]
pytestmark = [pytest.mark.lean]


@pytest.fixture(scope="module", autouse=True)
def built():
    prove.require()


def _spec(tmp_path: Path, name: str, text: str) -> Path:
    p = tmp_path / f"{name}.spec"
    p.write_text(text)
    return p


def test_prove_lrat_in_paths_evictable():
    assert "prove_lrat" in paths.EVICTABLE


def test_prove_mutants_script_anchors():
    r = subprocess.run(
        [sys.executable, str(REPO / "scripts" / "prove_mutants.py"), "--list"],
        capture_output=True,
        text=True,
        timeout=30,
    )
    assert r.returncode == 0, (r.stdout, r.stderr)
    assert "goal-skip-lrat-check" in r.stdout
    assert "provecheck-trust-cache-without-lrat" in r.stdout


def test_vacuous_requires_flagged_and_rare_nonvacuous_not_flagged(tmp_path: Path):
    ll = tmp_path / "copy.ll"
    ll.write_text(
        """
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
    )

    vac_spec = _spec(
        tmp_path,
        "vacuous",
        "\n".join([
            "kernel copy_u32",
            "grid 1",
            "threadgroup 1",
            "buffer 0 a u32[1]",
            "buffer 1 out u32[1]",
            "require a[0] == 1",
            "require a[0] == 2",
            "ensure out[0] == 999",
        ]) + "\n",
    )
    vac_cert = tmp_path / "vac_cert"
    r_vac = prove.prove(ll, vac_spec, samples=8, cert=str(vac_cert), use_cache=False)
    assert r_vac["status"] == "unknown", r_vac
    assert prove.EXIT[r_vac["status"]] != 0, r_vac
    assert r_vac["samples_passed_req"] == 0, r_vac
    assert r_vac["vacuous"] is True, r_vac
    assert "vacuous" in r_vac.get("reason", "").lower(), r_vac
    assert not vac_cert.exists(), "vacuous spec must not write --cert artifacts"
    rendered = prove.render(ll, vac_spec, r_vac)
    assert "WARNING:" in rendered and "vacuous" in rendered.lower(), rendered

    # Rare satisfiable precondition: 0 random samples hit 123456789, yet SAT confirms non-vacuous.
    rare_spec = _spec(
        tmp_path,
        "rare_sat",
        "\n".join([
            "kernel copy_u32",
            "grid 1",
            "threadgroup 1",
            "buffer 0 a u32[1]",
            "buffer 1 out u32[1]",
            "require a[0] == 123456789",
            "ensure out[0] == 123456789",
        ]) + "\n",
    )
    r_rare = prove.prove(ll, rare_spec, samples=4, use_cache=False)
    assert r_rare["status"] == "proved", r_rare
    assert r_rare["samples_passed_req"] == 0, r_rare
    assert r_rare["vacuous"] is False, r_rare
    assert "warning" not in r_rare, r_rare


def test_lrat_cache_hit_corrupt_rejection_and_no_cache(tmp_path: Path):
    ll = tmp_path / "add2.ll"
    ll.write_text(
        """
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
    )
    spec = _spec(
        tmp_path,
        "add2",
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
    cdir = tmp_path / "lrat_cache"

    # 1. Cold run populates cache
    r1 = prove.prove(ll, spec, slice_goals=True, use_cache=True, cache_dir=cdir)
    assert r1["status"] == "proved", r1
    assert r1["vacuous"] is False, r1
    assert r1["samples_passed_req"] > 0, r1
    cached_files = list(cdir.glob("*.lrat"))
    assert cached_files, f"expected cached .lrat files in {cdir}, got {r1}"
    assert r1["times"]["cache_hits"] == 0, r1

    # 2. Warm run hits cache and re-verifies with LRAT.check
    r2 = prove.prove(ll, spec, slice_goals=True, use_cache=True, cache_dir=cdir)
    assert r2["status"] == "proved", r2
    assert r2["times"]["cache_hits"] == len(cached_files), r2

    # 3. Corrupt every cached .lrat file: ProveCheck MUST reject the corrupt cache and re-solve via CaDiCaL
    for cf in cached_files:
        cf.write_bytes(b"corrupted-not-valid-lrat")
    r3 = prove.prove(ll, spec, slice_goals=True, use_cache=True, cache_dir=cdir)
    assert r3["status"] == "proved", r3
    assert r3["times"]["cache_hits"] == 0, r3
    # And the cache entry should now be healed with valid LRAT bytes
    r4 = prove.prove(ll, spec, slice_goals=True, use_cache=True, cache_dir=cdir)
    assert r4["status"] == "proved", r4
    assert r4["times"]["cache_hits"] == len(cached_files), r4

    # 4. use_cache=False bypasses cache completely
    r5 = prove.prove(ll, spec, slice_goals=True, use_cache=False, cache_dir=cdir)
    assert r5["status"] == "proved", r5
    assert r5["times"]["cache_hits"] == 0, r5


def test_simp_imm_short_circuit_and_cert_roundtrip(tmp_path: Path):
    ll = tmp_path / "id.ll"
    ll.write_text(
        """
define void @xor_self(i32 addrspace(1)* %a, i32 addrspace(1)* %out) {
entry:
  %va = load i32, i32 addrspace(1)* %a, align 4
  %z = xor i32 %va, %va
  store i32 %z, i32 addrspace(1)* %out, align 4
  ret void
}

!air.kernel = !{!0}
!0 = !{void (i32 addrspace(1)*, i32 addrspace(1)*)* @xor_self, !1, !2}
!1 = !{}
!2 = !{!3, !4}
!3 = !{i32 0, !"air.buffer", !"air.location_index", i32 0, i32 1, !"air.read", !"air.address_space", i32 1, !"air.arg_type_size", i32 4, !"air.arg_type_align_size", i32 4}
!4 = !{i32 1, !"air.buffer", !"air.location_index", i32 1, i32 1, !"air.write", !"air.address_space", i32 1, !"air.arg_type_size", i32 4, !"air.arg_type_align_size", i32 4}
"""
    )
    spec = _spec(
        tmp_path,
        "xor_self",
        "\n".join([
            "kernel xor_self",
            "grid 1",
            "threadgroup 1",
            "buffer 0 a u32[1]",
            "buffer 1 out u32[1]",
            "ensure out[0] == 0",
        ]) + "\n",
    )
    # Without --cert: Prog.simp reduces goal to .imm 1 -> trivial short-circuit with 0 proof bytes.
    r0 = prove.prove(ll, spec, slice_goals=False, use_cache=False)
    assert r0["status"] == "proved", r0
    assert r0["mode"] == "trivial", r0
    assert r0["times"].get("proof_bytes", 0) == 0, r0
    # With --cert: emits external-checker certificate and verifies cleanly on --check-cert.
    cert_dir = tmp_path / "cert_trivial"
    r1 = prove.prove(ll, spec, slice_goals=False, cert=str(cert_dir), use_cache=False)
    assert r1["status"] == "proved", r1
    r2 = prove.prove(ll, spec, slice_goals=False, check_cert=str(cert_dir), use_cache=False)
    assert r2["status"] == "proved", r2
