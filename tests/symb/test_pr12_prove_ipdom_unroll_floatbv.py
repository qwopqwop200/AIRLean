"""PR-12 tests for `airlean prove`: V35 (`--only`, `--conflicts`, `slice_details`),
V38 (`SpecBuilder`), V39-unroll (bounded symbolic loop unrolling),
V39-ipdom (acyclic diamond IPDOM merging), and V40c (exact `QF_BV` float lowering).
"""
from __future__ import annotations

import json
import subprocess
import sys
from pathlib import Path

import pytest

from airlean.checks import prove

pytestmark = [pytest.mark.lean, pytest.mark.toolchain]


@pytest.fixture(scope="module", autouse=True)
def built():
    prove.require()


def _metal(tmp_path: Path, name: str, text: str) -> Path:
    p = tmp_path / f"{name}.metal"
    p.write_text(text)
    return p


def _spec(tmp_path: Path, name: str, text: str) -> Path:
    p = tmp_path / f"{name}.spec"
    p.write_text(text)
    return p


# ---------------------------------------------------------------------------
# 1. V35: --only, --conflicts, and slice_details diagnostics
# ---------------------------------------------------------------------------

def test_v35_slice_details_only_partial_and_conflicts(tmp_path):
    src = _metal(
        tmp_path,
        "v35_add",
        """
#include <metal_stdlib>
using namespace metal;

kernel void add_u32(
    device const uint *a [[buffer(0)]],
    device const uint *b [[buffer(1)]],
    device uint *out [[buffer(2)]],
    uint gid [[thread_position_in_grid]])
{
    out[gid] = a[gid] + b[gid];
}
""",
    )
    spec = _spec(
        tmp_path,
        "v35_add",
        "\n".join([
            "kernel add_u32",
            "grid 4",
            "threadgroup 4",
            "buffer 0 a u32[4]",
            "buffer 1 b u32[4]",
            "buffer 2 out u32[4]",
            "ensure out[0] == a[0] + b[0]",
            "ensure out[1] == a[1] + b[1]",
            "ensure out[2] == a[2] + b[2]",
            "ensure out[3] == a[3] + b[3]",
        ]) + "\n",
    )

    r_full = prove.prove(src, spec, slice_goals=True, timeout=30)
    assert r_full["status"] == "proved", r_full
    assert isinstance(r_full["slices"], int) and r_full["slices"] >= 4
    details = r_full.get("slice_details")
    assert isinstance(details, list) and len(details) == r_full["slices"]
    assert all(d["status"] in ("valid", "trivial") and "label" in d and "ms" in d for d in details)

    # `--only` must NEVER return "proved": it must return "partial" with partial=True.
    r_only = prove.prove(src, spec, only=["0"], timeout=30)
    assert r_only["status"] == "partial", r_only
    assert r_only.get("partial") is True
    assert r_only.get("selected_slices") == 1
    assert r_only.get("total_slices") == r_full["slices"]
    assert prove.EXIT[r_only["status"]] == 3

    # `--only` must be rejected with `--cert`.
    r_bad_cert = prove.prove(src, spec, only=["0"], cert=tmp_path / "bad.cert", timeout=30)
    assert r_bad_cert["status"] == "error", r_bad_cert

    # `--conflicts` with a generous budget proves cleanly; tiny conflict limit is accepted cleanly.
    r_conf = prove.prove(src, spec, conflicts=100_000, timeout=30)
    assert r_conf["status"] == "proved", r_conf

    # CLI integration: `airlean prove --only 0 --conflicts 100000 --json` exits 3 (partial).
    proc = subprocess.run(
        [
            sys.executable, "-m", "airlean", "prove",
            str(src), str(spec),
            "--only", "0",
            "--conflicts", "100000",
            "--json",
        ],
        capture_output=True,
        text=True,
        check=False,
        timeout=120,
    )
    assert proc.returncode == 3, (proc.returncode, proc.stdout, proc.stderr)
    data = json.loads(proc.stdout)
    assert data["status"] == "partial"
    assert data["partial"] is True
    assert data["selected_slices"] == 1


# ---------------------------------------------------------------------------
# 2. V38: Kani-style Python SpecBuilder
# ---------------------------------------------------------------------------

def test_v38_spec_builder_proved_and_refuted(tmp_path):
    src = _metal(
        tmp_path,
        "v38_scale",
        """
#include <metal_stdlib>
using namespace metal;

kernel void scale_u32(
    device const uint *x [[buffer(0)]],
    device uint *y [[buffer(1)]],
    constant uint &k [[buffer(2)]],
    uint gid [[thread_position_in_grid]])
{
    y[gid] = x[gid] * k;
}
""",
    )
    sb = (
        prove.SpecBuilder("scale_u32")
        .grid(4)
        .threadgroup(4)
        .buf("x", 0, "u32", 4)
        .buf("y", 1, "u32", 4)
        .buf("k", 2, "u32")
        .require("k <= 10")
        .ensure("for i in 0..4: y[i] == x[i] * k")
    )
    rendered = sb.render()
    assert "kernel scale_u32" in rendered
    assert "require k <= 10" in rendered

    r_ok = sb.prove(src, timeout=30)
    assert r_ok["status"] == "proved", r_ok

    sb_bug = (
        prove.SpecBuilder("scale_u32")
        .grid(4)
        .threadgroup(4)
        .buf("x", 0, "u32", 4)
        .buf("y", 1, "u32", 4)
        .buf("k", 2, "u32")
        .require("k <= 10")
        .ensure("for i in 0..4: y[i] == x[i] * k + 1")
    )
    r_bad = sb_bug.prove(src, timeout=30)
    assert r_bad["status"] == "refuted", r_bad


# ---------------------------------------------------------------------------
# 3. V39-unroll: Bounded symbolic loop unrolling (proved / refuted / unknown)
# ---------------------------------------------------------------------------

def test_v39_symbolic_loop_unroll_proved_refuted_unknown(tmp_path):
    src = _metal(
        tmp_path,
        "v39_loop",
        """
#include <metal_stdlib>
using namespace metal;

kernel void sum_prefix_u32(
    device const uint *src [[buffer(0)]],
    device uint *dst [[buffer(1)]],
    constant uint &n [[buffer(2)]],
    uint gid [[thread_position_in_grid]])
{
    if (gid == 0) {
        uint acc = 0;
        for (uint i = 0; i < n; i++) {
            acc += src[i];
        }
        dst[0] = acc;
    }
}
""",
    )
    # Proved: `n <= 4`, buffer has 4 elements, unroll bound 8 covers all iterations.
    r_ok = (
        prove.SpecBuilder("sum_prefix_u32")
        .grid(1)
        .threadgroup(1)
        .buf("src", 0, "u32", 4)
        .buf("dst", 1, "u32", 1)
        .buf("n", 2, "u32")
        .require("n <= 4")
        .ensure("n == 0 || dst[0] == (n == 1 ? src[0] : (n == 2 ? src[0] + src[1] : (n == 3 ? src[0] + src[1] + src[2] : src[0] + src[1] + src[2] + src[3])))")
        .prove(src, max_unroll=8, cert=tmp_path / "loop.cert", timeout=30)
    )
    assert r_ok["status"] == "proved", r_ok
    r_chk = prove.prove(
        src,
        _spec(
            tmp_path,
            "loop_ok",
            "\n".join([
                "kernel sum_prefix_u32",
                "grid 1",
                "threadgroup 1",
                "buffer 0 src u32[4]",
                "buffer 1 dst u32[1]",
                "buffer 2 n u32",
                "require n <= 4",
                "ensure n == 0 || dst[0] == (n == 1 ? src[0] : (n == 2 ? src[0] + src[1] : (n == 3 ? src[0] + src[1] + src[2] : src[0] + src[1] + src[2] + src[3])))",
            ]) + "\n",
        ),
        max_unroll=8,
        check_cert=tmp_path / "loop.cert",
        timeout=30,
    )
    assert r_chk["status"] == "proved", r_chk

    # Refuted: `n <= 6` reads `src[4]` out of bounds on a 4-element buffer.
    r_oob = (
        prove.SpecBuilder("sum_prefix_u32")
        .grid(1)
        .threadgroup(1)
        .buf("src", 0, "u32", 4)
        .buf("dst", 1, "u32", 1)
        .buf("n", 2, "u32")
        .require("n <= 6")
        .ensure("dst[0] == dst[0]")
        .prove(src, max_unroll=8, timeout=30)
    )
    assert r_oob["status"] == "refuted", r_oob

    # Unknown (NOT falsely refuted, NOT falsely proved): safe `n <= 4` with too-small `--max-unroll 2`.
    r_unk = (
        prove.SpecBuilder("sum_prefix_u32")
        .grid(1)
        .threadgroup(1)
        .buf("src", 0, "u32", 4)
        .buf("dst", 1, "u32", 1)
        .buf("n", 2, "u32")
        .require("n <= 4")
        .ensure("dst[0] == dst[0]")
        .prove(src, max_unroll=2, timeout=30)
    )
    assert r_unk["status"] == "unknown", r_unk


# ---------------------------------------------------------------------------
# 4. V39-ipdom: Acyclic diamond IPDOM path merging (12 sequential diamonds)
# ---------------------------------------------------------------------------

def test_v39_ipdom_12_sequential_diamonds_proved_and_refuted(tmp_path):
    # 12 sequential independent data-dependent `if/else` diamonds = 2^12 = 4096 paths
    # without IPDOM merging (far above `maxPaths = 512`), collapsed linearly with V39-ipdom.
    # Use a side-effecting conditional store or volatile-style dependency via device buffer so
    # Clang emits actual control-flow `br i1` diamonds rather than pure `select` instructions.
    arms = "\n".join(
        f"""
    if ((x & {1 << k}u) != 0u) {{
        acc += 1u;
        scratch[{k}] = acc;
    }} else {{
        acc += 2u;
        scratch[{k}] = acc;
    }}"""
        for k in range(12)
    )
    src = _metal(
        tmp_path,
        "v39_diamonds",
        f"""
#include <metal_stdlib>
using namespace metal;

kernel void twelve_diamonds(
    device const uint *inp [[buffer(0)]],
    device uint *scratch [[buffer(1)]],
    device uint *out [[buffer(2)]],
    uint gid [[thread_position_in_grid]])
{{
    uint x = inp[gid];
    uint acc = 0u;
{arms}
    out[gid] = acc;
}}
""",
    )
    r_ok = (
        prove.SpecBuilder("twelve_diamonds")
        .grid(1)
        .threadgroup(1)
        .buf("inp", 0, "u32", 1)
        .buf("scratch", 1, "u32", 12)
        .buf("out", 2, "u32", 1)
        .ensure("out[0] >= 12 && out[0] <= 24")
        .prove(src, timeout=30)
    )
    assert r_ok["status"] == "proved", r_ok

    # Refuted variant: tighten upper bound to `<= 23` (violated when `x == 0` gives `acc == 24`).
    r_bad = (
        prove.SpecBuilder("twelve_diamonds")
        .grid(1)
        .threadgroup(1)
        .buf("inp", 0, "u32", 1)
        .buf("scratch", 1, "u32", 12)
        .buf("out", 2, "u32", 1)
        .ensure("out[0] >= 12 && out[0] <= 23")
        .prove(src, timeout=30)
    )
    assert r_bad["status"] == "refuted", r_bad


# ---------------------------------------------------------------------------
# 5. V40c: Exact QF_BV float lowering (fneg, fabs, fcmp, fmin/fmax, saturate)
# ---------------------------------------------------------------------------

def test_v40c_exact_float_bv_proved_and_refuted(tmp_path):
    src = _metal(
        tmp_path,
        "v40c_float",
        """
#include <metal_stdlib>
using namespace metal;

kernel void float_bv_ops(
    device const float *a [[buffer(0)]],
    device const float *b [[buffer(1)]],
    device float *out_neg [[buffer(2)]],
    device float *out_abs [[buffer(3)]],
    device uint *out_cmp [[buffer(4)]],
    device float *out_max [[buffer(5)]],
    device float *out_sat [[buffer(6)]],
    uint gid [[thread_position_in_grid]])
{
    float x = a[gid];
    float y = b[gid];
    // Double negation is bit-exact identity (even on -0.0 and NaN).
    out_neg[gid] = -(-x);
    // fabs(-x) == fabs(x) bit-for-bit.
    out_abs[gid] = fabs(-x);
    // Ordered comparison: if x > y then 1 else 0; note -0.0 == +0.0 and NaN -> 0.
    out_cmp[gid] = (x > y) ? 1u : 0u;
    // fmax and saturate via `precise::` emit exact IEEE/Metal `air.fmax` and `air.saturate`
    // (default `fmax` under Metal's fast-math compiles to `air.fast_fmax`).
    out_max[gid] = precise::fmax(x, y);
    // saturate(x) always clears sign bit and clamps into [0.0, 1.0] (NaN -> +0.0).
    out_sat[gid] = precise::saturate(x);
}
""",
    )
    # Compile with `-fno-fast-math` so Metal emits exact IEEE-754 `fcmp`/`fneg`/`fabs`/`fmax`/`saturate`
    # (fast-math `fcmp fast` is intentionally treated as approximate by `Prove/Exec.lean`).
    from airlean.air.compile import compile_metal
    ll = compile_metal(src, fast_math=False)

    # 1) Proved: bit-level identities that previously failed as opaque unknowns!
    r_ok = (
        prove.SpecBuilder("float_bv_ops")
        .grid(1)
        .threadgroup(1)
        .buf("a", 0, "f32", 1)
        .buf("b", 1, "f32", 1)
        .buf("out_neg", 2, "f32", 1)
        .buf("out_abs", 3, "f32", 1)
        .buf("out_cmp", 4, "u32", 1)
        .buf("out_max", 5, "f32", 1)
        .buf("out_sat", 6, "f32", 1)
        .ensure("bits(out_neg[0]) == bits(a[0])")
        .ensure("bits(out_abs[0]) == (bits(a[0]) & 0x7fffffff)")
        .ensure("bits(a[0]) != bits(b[0]) || out_cmp[0] == 0")
        .ensure("bits(out_sat[0]) <= 0x3f800000")
        .prove(ll, timeout=30)
    )
    assert r_ok["status"] == "proved", r_ok

    # 2) Proved: fmax on non-subnormal inputs returns either `a[0]` or `b[0]` bit-for-bit.
    r_max = (
        prove.SpecBuilder("float_bv_ops")
        .grid(1)
        .threadgroup(1)
        .buf("a", 0, "f32", 1)
        .buf("b", 1, "f32", 1)
        .buf("out_neg", 2, "f32", 1)
        .buf("out_abs", 3, "f32", 1)
        .buf("out_cmp", 4, "u32", 1)
        .buf("out_max", 5, "f32", 1)
        .buf("out_sat", 6, "f32", 1)
        .require("(bits(a[0]) & 0x7f800000) != 0 && (bits(b[0]) & 0x7f800000) != 0")
        .ensure("bits(out_max[0]) == bits(a[0]) || bits(out_max[0]) == bits(b[0])")
        .prove(ll, timeout=30)
    )
    assert r_max["status"] == "proved", r_max

    # 3) Refuted: claiming `saturate(x)` is always `<= 0.5f` (`0x3f000000`) is refuted (e.g. x = 1.0f)!
    r_bad = (
        prove.SpecBuilder("float_bv_ops")
        .grid(1)
        .threadgroup(1)
        .buf("a", 0, "f32", 1)
        .buf("b", 1, "f32", 1)
        .buf("out_neg", 2, "f32", 1)
        .buf("out_abs", 3, "f32", 1)
        .buf("out_cmp", 4, "u32", 1)
        .buf("out_max", 5, "f32", 1)
        .buf("out_sat", 6, "f32", 1)
        .ensure("bits(out_sat[0]) <= 0x3f000000")
        .prove(ll, timeout=30)
    )
    assert r_bad["status"] == "refuted", r_bad
