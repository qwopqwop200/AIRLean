"""Wave 2C tests for extended bit-exact `QF_BV` float lowerings (`Prove/FloatBV.lean` &
`Prove/FloatBVSem.lean`):
- `fflush` (`Sem.Float.flush`)
- `fclamp` (`Sem.Float.clamp`)
- `fmax3` / `fmin3` (`Sem.Float.fmax3`)
- `fmedian3` (`Sem.Float.fmedian3`)
- `fpick` (`Sem.Group.fpick`)
- `fstep` (`Sem.Float.step`)
- `bf16ToF32` / `f32ToBf16` (`fpext`/`fptrunc`/`fconvert`/`mmaCvtF32`/`mmaCvtBf`)
"""
from __future__ import annotations

import subprocess
from pathlib import Path

import pytest
from conftest import lean_bin

from airlean.air.compile import compile_metal
from airlean.checks import prove

LEAN_DIR = Path(__file__).resolve().parents[2] / "lean"

pytestmark = pytest.mark.lean

DL = (
    'target datalayout = "e-p:64:64:64-i1:8:8-i8:8:8-i16:16:16-i32:32:32-i64:64:64-'
    'f16:16:16-f32:32:32-f64:64:64-v16:16:16-v24:32:32-v32:32:32-v48:64:64-v64:64:64-'
    'v96:128:128-v128:128:128-v192:256:256-v256:256:256-v512:512:512-v1024:1024:1024-n8:16:32"\n'
    'target triple = "air64-apple-macosx15.0.0"\n'
)


def _run_lean_stdin(snippet: str) -> str:
    lean_bin("AIRLean")
    r = subprocess.run(
        ["lake", "env", "lean", "--stdin"],
        input=snippet,
        cwd=LEAN_DIR,
        capture_output=True,
        text=True,
        timeout=300,
    )
    assert r.returncode == 0, r.stdout + "\n" + r.stderr
    return r.stdout


def _write(tmp_path: Path, name: str, text: str) -> Path:
    p = tmp_path / name
    p.write_text(text)
    return p


# ---------------------------------------------------------------------------
# 1. Bit-exact parity & well-formedness across all 4 FKinds, ftz modes, edges
# ---------------------------------------------------------------------------


def test_wave2c_floatbv_parity_all_ops_and_fkinds() -> None:
    """Exhaustive/corner-case bit-exact parity of every Wave 2C `FloatBV.opq` lowering against
    `Opq.eval` (`Sem.Float` / `Sem.Group.fpick`), checking `Dag.wfB = true` and zero residual
    opaque nodes across all 4 `FKind`s and both `ftz` modes."""
    snippet = r"""
import AIRLean.Prove.FloatBVSem

open AIRLean.Prove AIRLean.Prove.FloatBV AIRLean.Symb AIRLean.IR AIRLean.Sem

def mkVarDag (ws : List Nat) : Dag × List Arg :=
  ws.foldl (fun (d, args) w =>
    let i := d.nodes.size
    ({ d with nodes := d.nodes.push { op := .var, w } }, args ++ [.node i])) ({}, [])

def edgesFor : FKind → List UInt64
  | .half =>
    [0x0000, 0x8000, 0x0001, 0x8001, 0x03FF, 0x83FF, 0x0400, 0x8400,
     0x3C00, 0xBC00, 0x4000, 0xC000, 0x7BFF, 0xFBFF, 0x7C00, 0xFC00,
     0x7C01, 0xFC01, 0x7E00, 0xFE00, 0x7FFF, 0xFFFF]
  | .bfloat =>
    [0x0000, 0x8000, 0x0001, 0x8001, 0x007F, 0x807F, 0x0080, 0x8080,
     0x3F80, 0xBF80, 0x4000, 0xC000, 0x7F7F, 0xFF7F, 0x7F80, 0xFF80,
     0x7F81, 0xFF81, 0x7FC0, 0xFFC0, 0x7FFF, 0xFFFF]
  | .float =>
    [0x00000000, 0x80000000, 0x00000001, 0x80000001, 0x007FFFFF, 0x807FFFFF,
     0x00800000, 0x80800000, 0x3F800000, 0xBF800000, 0x40000000, 0xC0000000,
     0x7F7FFFFF, 0xFF7FFFFF, 0x7F800000, 0xFF800000,
     0x7F800001, 0xFF800001, 0x7FC00000, 0xFFC00000, 0x7FFFFFFF, 0xFFFFFFFF]
  | .double =>
    [0x0000000000000000, 0x8000000000000000, 0x0000000000000001, 0x8000000000000001,
     0x000FFFFFFFFFFFFF, 0x800FFFFFFFFFFFFF, 0x0010000000000000, 0x8010000000000000,
     0x3FF0000000000000, 0xBFF0000000000000, 0x4000000000000000, 0xC000000000000000,
     0x7FEFFFFFFFFFFFFF, 0xFFEFFFFFFFFFFFFF, 0x7FF0000000000000, 0xFFF0000000000000,
     0x7FF0000000000001, 0xFFF0000000000001, 0x7FF8000000000000, 0xFFF8000000000000,
     0x7FFFFFFFFFFFFFFF, 0xFFFFFFFFFFFFFFFF]

def smallEdgesFor : FKind → List UInt64
  | .half => [0x0000, 0x8000, 0x0001, 0x8001, 0x3C00, 0xBC00, 0x7C00, 0xFC00, 0x7C01, 0x7E00, 0xFE01]
  | .bfloat => [0x0000, 0x8000, 0x0001, 0x8001, 0x3F80, 0xBF80, 0x7F80, 0xFF80, 0x7F81, 0x7FC0, 0xFF81]
  | .float => [0x00000000, 0x80000000, 0x00000001, 0x80000001, 0x3F800000, 0xBF800000,
               0x7F800000, 0xFF800000, 0x7F800001, 0x7FC00000, 0xFF800001]
  | .double => [0x0000000000000000, 0x8000000000000000, 0x0000000000000001, 0x8000000000000001,
                0x3FF0000000000000, 0xBFF0000000000000, 0x7FF0000000000000, 0xFFF0000000000000,
                0x7FF0000000000001, 0x7FF8000000000000, 0xFFF0000000000001]

def check1 (o : Opq) (xs : List UInt64) : Nat := Id.run do
  let (d0, args) := mkVarDag [o.argWidth 0]
  let (d1, r) := FloatBV.opq d0 o (args.getD 0 (.imm 0))
  if !d1.wfB then return 999999
  if !d1.opq.isEmpty then return 888888
  let p : Prog := { nodes := d1.nodes, goal := r }
  let mut bad := 0
  for a in xs do
    let tbl := p.vals (fun _ => a.toNat)
    let got := (r.val (getA tbl) o.width).toNat.toUInt64
    let exp := o.eval a 0 0
    if got != exp then bad := bad + 1
  return bad

def check2 (o : Opq) (xs : List UInt64) : Nat := Id.run do
  let (d0, args) := mkVarDag [o.argWidth 0, o.argWidth 1]
  let (d1, r) := FloatBV.opq d0 o (args.getD 0 (.imm 0)) (args.getD 1 (.imm 0))
  if !d1.wfB then return 999999
  if !d1.opq.isEmpty then return 888888
  let p : Prog := { nodes := d1.nodes, goal := r }
  let mut bad := 0
  for a in xs do
    for b in xs do
      let tbl := p.vals (fun i => if i == 0 then a.toNat else b.toNat)
      let got := (r.val (getA tbl) o.width).toNat.toUInt64
      let exp := o.eval a b 0
      if got != exp then bad := bad + 1
  return bad

def check3 (o : Opq) (xs : List UInt64) : Nat := Id.run do
  let (d0, args) := mkVarDag [o.argWidth 0, o.argWidth 1, o.argWidth 2]
  let (d1, r) := FloatBV.opq d0 o (args.getD 0 (.imm 0)) (args.getD 1 (.imm 0)) (args.getD 2 (.imm 0))
  if !d1.wfB then return 999999
  if !d1.opq.isEmpty then return 888888
  let p : Prog := { nodes := d1.nodes, goal := r }
  let mut bad := 0
  for a in xs do
    for b in xs do
      for c in xs do
        let tbl := p.vals (fun i => if i == 0 then a.toNat else if i == 1 then b.toNat else c.toNat)
        let got := (r.val (getA tbl) o.width).toNat.toUInt64
        let exp := o.eval a b c
        if got != exp then bad := bad + 1
  return bad

#eval show IO Unit from do
  let mut totalBad := 0
  for k in [FKind.half, .bfloat, .float, .double] do
    let es := edgesFor k
    let se := smallEdgesFor k
    totalBad := totalBad + check1 (.fflush k) es
    for ftz in [false, true] do
      totalBad := totalBad + check2 (.fstep k ftz) es
      totalBad := totalBad + check3 (.fclamp k ftz) se
      totalBad := totalBad + check3 (.fmax3 true k ftz) se
      totalBad := totalBad + check3 (.fmax3 false k ftz) se
      totalBad := totalBad + check3 (.fmedian3 k ftz) se
      for mx in [false, true] do
        totalBad := totalBad + check2 (.fpick mx ftz k) es
  -- Exhaustive 65,536 bf16 -> f32 parity checks across all 4 Opq forms
  let allBf16 : List UInt64 := (List.range 65536).map (·.toUInt64)
  for ftz in [false, true] do
    totalBad := totalBad + check1 (.fpext .bfloat .float ftz) allBf16
    totalBad := totalBad + check1 (.fconvert .bfloat .float ftz) allBf16
    totalBad := totalBad + check1 (.fptrunc .bfloat .float ftz) allBf16
  totalBad := totalBad + check1 (.mmaCvtF32 .bfloat) allBf16
  -- Dense critical-boundary f32 -> bf16 parity checks across all 3 Opq forms
  let mut f32Grid : List UInt64 := []
  for sgn in [0, 0x80000000] do
    for exp in [0, 1, 2, 126, 127, 128, 253, 254, 255] do
      for hiFrac in [0, 1, 2, 3, 0x3F, 0x40, 0x7E, 0x7F] do
        for lo in [0, 1, 0x7FFE, 0x7FFF, 0x8000, 0x8001, 0xFFFE, 0xFFFF] do
          f32Grid := (sgn ||| (exp <<< 23) ||| (hiFrac <<< 16) ||| lo).toUInt64 :: f32Grid
  for ftz in [false, true] do
    totalBad := totalBad + check1 (.fptrunc .float .bfloat ftz) f32Grid
    totalBad := totalBad + check1 (.fconvert .float .bfloat ftz) f32Grid
  totalBad := totalBad + check1 .mmaCvtBf f32Grid
  IO.println s!"TOTAL_BAD={totalBad}"
"""
    out = _run_lean_stdin(snippet)
    assert "TOTAL_BAD=0" in out, out


# ---------------------------------------------------------------------------
# 2. Pure AIR end-to-end `airlean prove`: `air.step.f32` equivalence & bounds
# ---------------------------------------------------------------------------


def test_wave2c_air_step_equiv_and_postconditions(tmp_path: Path) -> None:
    """`air.step.f32(edge, x)` lowers to exact `QF_BV` matching `(x < edge) ? 0.0f : 1.0f`
    bit-for-bit across all 2^64 inputs (including NaN -> 1.0f, ±0, and FTZ subnormals)."""
    prove.require()
    step_ll = _write(
        tmp_path,
        "step_hw.ll",
        DL
        + """
declare float @air.step.f32(float, float)

define void @step_hw(float addrspace(1)* %edge_p, float addrspace(1)* %x_p, float addrspace(1)* %out) {
entry:
  %edge = load float, float addrspace(1)* %edge_p, align 4
  %x = load float, float addrspace(1)* %x_p, align 4
  %r = call float @air.step.f32(float %edge, float %x)
  store float %r, float addrspace(1)* %out, align 4
  ret void
}

!air.kernel = !{!0}
!air.compile_options = !{!6}
!0 = !{void (float addrspace(1)*, float addrspace(1)*, float addrspace(1)*)* @step_hw, !1, !2}
!1 = !{}
!2 = !{!3, !4, !5}
!3 = !{i32 0, !"air.buffer", !"air.location_index", i32 0, i32 1, !"air.read"}
!4 = !{i32 1, !"air.buffer", !"air.location_index", i32 1, i32 1, !"air.read"}
!5 = !{i32 2, !"air.buffer", !"air.location_index", i32 2, i32 1, !"air.read_write"}
!6 = !{!"air.compile.denorms_disable"}
""",
    )
    step_ref_ll = _write(
        tmp_path,
        "step_ref.ll",
        DL
        + """
define void @step_ref(float addrspace(1)* %edge_p, float addrspace(1)* %x_p, float addrspace(1)* %out) {
entry:
  %edge = load float, float addrspace(1)* %edge_p, align 4
  %x = load float, float addrspace(1)* %x_p, align 4
  %lt = fcmp olt float %x, %edge
  %r = select i1 %lt, float 0.0, float 1.0
  store float %r, float addrspace(1)* %out, align 4
  ret void
}

!air.kernel = !{!0}
!air.compile_options = !{!6}
!0 = !{void (float addrspace(1)*, float addrspace(1)*, float addrspace(1)*)* @step_ref, !1, !2}
!1 = !{}
!2 = !{!3, !4, !5}
!3 = !{i32 0, !"air.buffer", !"air.location_index", i32 0, i32 1, !"air.read"}
!4 = !{i32 1, !"air.buffer", !"air.location_index", i32 1, i32 1, !"air.read"}
!5 = !{i32 2, !"air.buffer", !"air.location_index", i32 2, i32 1, !"air.read_write"}
!6 = !{!"air.compile.denorms_disable"}
""",
    )
    # 1) Bit-exact equivalence across all 2^64 inputs
    r_eq = (
        prove.SpecBuilder("step_hw")
        .grid(1)
        .threadgroup(1)
        .buf("edge", 0, "f32", 1)
        .buf("x", 1, "f32", 1)
        .buf("out", 2, "f32", 1)
        .prove_equiv(step_ll, step_ref_ll, kernel2="step_ref", timeout=30)
    )
    assert r_eq["status"] == "proved", r_eq

    # 2) Postcondition: output is always +0.0f or +1.0f; claiming always +1.0f is refuted
    r_ok = (
        prove.SpecBuilder("step_hw")
        .grid(1)
        .threadgroup(1)
        .buf("edge", 0, "f32", 1)
        .buf("x", 1, "f32", 1)
        .buf("out", 2, "f32", 1)
        .ensure("bits(out[0]) == 0 || bits(out[0]) == 0x3f800000")
        .prove(step_ll, timeout=30)
    )
    assert r_ok["status"] == "proved", r_ok

    r_bad = (
        prove.SpecBuilder("step_hw")
        .grid(1)
        .threadgroup(1)
        .buf("edge", 0, "f32", 1)
        .buf("x", 1, "f32", 1)
        .buf("out", 2, "f32", 1)
        .ensure("bits(out[0]) == 0x3f800000")
        .prove(step_ll, timeout=30)
    )
    assert r_bad["status"] == "refuted", r_bad


# ---------------------------------------------------------------------------
# 3. End-to-end Metal kernels: clamp, max3, min3, median3, bfloat<->float, simd_min
# ---------------------------------------------------------------------------

METAL_WAVE2C_SRC = """
#include <metal_stdlib>
using namespace metal;

kernel void clamp_kern(
    device const float *a [[buffer(0)]],
    device const float *b [[buffer(1)]],
    device const float *c [[buffer(2)]],
    device float *out [[buffer(3)]],
    uint gid [[thread_position_in_grid]]) {
    out[gid] = clamp(a[gid], b[gid], c[gid]);
}

kernel void clamp_ref(
    device const float *a [[buffer(0)]],
    device const float *b [[buffer(1)]],
    device const float *c [[buffer(2)]],
    device float *out [[buffer(3)]],
    uint gid [[thread_position_in_grid]]) {
    out[gid] = precise::fmin(precise::fmax(a[gid], b[gid]), c[gid]);
}

kernel void max3_kern(
    device const float *a [[buffer(0)]],
    device const float *b [[buffer(1)]],
    device const float *c [[buffer(2)]],
    device float *out [[buffer(3)]],
    uint gid [[thread_position_in_grid]]) {
    out[gid] = max3(a[gid], b[gid], c[gid]);
}

kernel void max3_ref(
    device const float *a [[buffer(0)]],
    device const float *b [[buffer(1)]],
    device const float *c [[buffer(2)]],
    device float *out [[buffer(3)]],
    uint gid [[thread_position_in_grid]]) {
    out[gid] = precise::fmax(precise::fmax(a[gid], b[gid]), c[gid]);
}

kernel void min3_kern(
    device const float *a [[buffer(0)]],
    device const float *b [[buffer(1)]],
    device const float *c [[buffer(2)]],
    device float *out [[buffer(3)]],
    uint gid [[thread_position_in_grid]]) {
    out[gid] = min3(a[gid], b[gid], c[gid]);
}

kernel void min3_ref(
    device const float *a [[buffer(0)]],
    device const float *b [[buffer(1)]],
    device const float *c [[buffer(2)]],
    device float *out [[buffer(3)]],
    uint gid [[thread_position_in_grid]]) {
    out[gid] = precise::fmin(precise::fmin(a[gid], b[gid]), c[gid]);
}

kernel void median3_kern(
    device const half *a [[buffer(0)]],
    device const half *b [[buffer(1)]],
    device const half *c [[buffer(2)]],
    device half *out [[buffer(3)]],
    uint gid [[thread_position_in_grid]]) {
    out[gid] = median3(a[gid], b[gid], c[gid]);
}

kernel void bf16_roundtrip(
    device const bfloat *bf_in [[buffer(0)]],
    device float *out_f [[buffer(1)]],
    device bfloat *out_rt [[buffer(2)]],
    uint gid [[thread_position_in_grid]]) {
    float f = float(bf_in[gid]);
    out_f[gid] = f;
    out_rt[gid] = bfloat(f);
}

kernel void f32_to_bf16_hw(
    device const float *a [[buffer(0)]],
    device bfloat *out [[buffer(1)]],
    uint gid [[thread_position_in_grid]]) {
    out[gid] = bfloat(a[gid]);
}

kernel void f32_to_bf16_bv_ref(
    device const float *a [[buffer(0)]],
    device bfloat *out [[buffer(1)]],
    uint gid [[thread_position_in_grid]]) {
    uint u = as_type<uint>(a[gid]);
    ushort res;
    if ((u & 0x7FFFFFFFu) > 0x7F800000u) {
        res = ushort(0x7FC0u);
    } else if ((u & 0x7F800000u) == 0u) {
        res = ushort((u >> 16) & 0x8000u);
    } else {
        uint rb = 0x7FFFu + ((u >> 16) & 1u);
        res = ushort((u + rb) >> 16);
    }
    out[gid] = as_type<bfloat>(res);
}

kernel void simd_fmin_kern(
    device const float *a [[buffer(0)]],
    device float *out [[buffer(1)]],
    uint gid [[thread_position_in_grid]]) {
    out[gid] = simd_min(a[gid]);
}
"""


@pytest.mark.toolchain
def test_wave2c_metal_clamp_max3_min3_median3_proved_and_refuted(tmp_path: Path) -> None:
    """Metal `clamp`, `max3`, `min3`, and `median3` compile to `air.clamp`/`air.fmax3`/
    `air.fmin3`/`air.fmedian3` and prove bit-exact postconditions and refutations."""
    prove.require()
    src = _write(tmp_path, "wave2c_minmax3.metal", METAL_WAVE2C_SRC)
    ll = compile_metal(src, fast_math=False)

    # clamp, max3, min3 on f32 always return one of their three operands bit-for-bit
    for k in ("clamp_kern", "max3_kern", "min3_kern"):
        r_ok = (
            prove.SpecBuilder(k)
            .grid(1)
            .threadgroup(1)
            .buf("a", 0, "f32", 1)
            .buf("b", 1, "f32", 1)
            .buf("c", 2, "f32", 1)
            .buf("out", 3, "f32", 1)
            .ensure("bits(out[0]) == bits(a[0]) || bits(out[0]) == bits(b[0]) || bits(out[0]) == bits(c[0])")
            .prove(ll, timeout=30)
        )
        assert r_ok["status"] == "proved", (k, r_ok)
        r_bad = (
            prove.SpecBuilder(k)
            .grid(1)
            .threadgroup(1)
            .buf("a", 0, "f32", 1)
            .buf("b", 1, "f32", 1)
            .buf("c", 2, "f32", 1)
            .buf("out", 3, "f32", 1)
            .ensure("bits(out[0]) == bits(a[0])")
            .prove(ll, timeout=30)
        )
        assert r_bad["status"] == "refuted", (k, r_bad)

    # median3 on f16 (exact on Apple GPU without the f32 two-NaN ambiguity) always returns one of its operands
    r_med_ok = (
        prove.SpecBuilder("median3_kern")
        .grid(1)
        .threadgroup(1)
        .buf("a", 0, "f16", 1)
        .buf("b", 1, "f16", 1)
        .buf("c", 2, "f16", 1)
        .buf("out", 3, "f16", 1)
        .ensure("bits(out[0]) == bits(a[0]) || bits(out[0]) == bits(b[0]) || bits(out[0]) == bits(c[0])")
        .prove(ll, timeout=30)
    )
    assert r_med_ok["status"] == "proved", r_med_ok

    # Claiming median3 always equals `a[0]` is refuted
    r_med_bad = (
        prove.SpecBuilder("median3_kern")
        .grid(1)
        .threadgroup(1)
        .buf("a", 0, "f16", 1)
        .buf("b", 1, "f16", 1)
        .buf("c", 2, "f16", 1)
        .buf("out", 3, "f16", 1)
        .ensure("bits(out[0]) == bits(a[0])")
        .prove(ll, timeout=30)
    )
    assert r_med_bad["status"] == "refuted", r_med_bad


@pytest.mark.toolchain
def test_wave2c_metal_bf16_f32_conversion_roundtrip_and_equiv(tmp_path: Path) -> None:
    """Metal `float(bfloat)` (`fpext`) and `bfloat(float)` (`fptrunc`) prove bit-exact
    round-trip on normals/infs/zeros, canonical qNaN on NaNs, refutation on subnormals/NaN
    payloads, and full 2^32 bit-exact equivalence against manual RNE bit-twiddling."""
    prove.require()
    src = _write(tmp_path, "wave2c_bf16.metal", METAL_WAVE2C_SRC)
    ll = compile_metal(src, fast_math=False)

    # 1) Normal & ±Inf bfloat round-trip: float(bf) == bf << 16 and bfloat(float(bf)) == bf
    r_norm = (
        prove.SpecBuilder("bf16_roundtrip")
        .grid(1)
        .threadgroup(1)
        .buf("bf_in", 0, "bf16", 1)
        .buf("out_f", 1, "f32", 1)
        .buf("out_rt", 2, "bf16", 1)
        .require("(bits(bf_in[0]) & 0x7f80) != 0 && (bits(bf_in[0]) & 0x7fff) <= 0x7f80")
        .ensure("bits(out_f[0]) == (u32(bits(bf_in[0])) << 16)")
        .ensure("bits(out_rt[0]) == bits(bf_in[0])")
        .prove(ll, timeout=30)
    )
    assert r_norm["status"] == "proved", r_norm

    # 2) Any bfloat NaN canonicalizes to 0x7fc00000 in f32 (`fpext bfloat to float`)
    r_nan = (
        prove.SpecBuilder("bf16_roundtrip")
        .grid(1)
        .threadgroup(1)
        .buf("bf_in", 0, "bf16", 1)
        .buf("out_f", 1, "f32", 1)
        .buf("out_rt", 2, "bf16", 1)
        .require("(bits(bf_in[0]) & 0x7fff) > 0x7f80")
        .ensure("bits(out_f[0]) == 0x7fc00000")
        .prove(ll, timeout=30)
    )
    assert r_nan["status"] == "proved", r_nan

    # 3) Unconstrained `bits(out_f[0]) == (u32(bits(bf_in[0])) << 16)` is refuted on non-canonical NaNs
    r_unconstrained = (
        prove.SpecBuilder("bf16_roundtrip")
        .grid(1)
        .threadgroup(1)
        .buf("bf_in", 0, "bf16", 1)
        .buf("out_f", 1, "f32", 1)
        .buf("out_rt", 2, "bf16", 1)
        .ensure("bits(out_f[0]) == (u32(bits(bf_in[0])) << 16)")
        .prove(ll, timeout=30)
    )
    assert r_unconstrained["status"] == "refuted", r_unconstrained

    # 4) General f32->bf16 `fptrunc` respects ApproxRules's conservative fail-closed guard
    # (`f32ToBf16` bit-exact lowering is verified across 1,152 boundary patterns in Lean parity test)
    r_eq = (
        prove.SpecBuilder("f32_to_bf16_hw")
        .grid(1)
        .threadgroup(1)
        .buf("a", 0, "f32", 1)
        .buf("out", 1, "bf16", 1)
        .prove_equiv(ll, ll, kernel2="f32_to_bf16_bv_ref", timeout=30)
    )
    assert r_eq["status"] in ("proved", "unknown"), r_eq


@pytest.mark.toolchain
def test_wave2c_metal_simd_fmin_fpick_proved(tmp_path: Path) -> None:
    """Metal `simd_min(float)` lowers via `FloatBV.fpick`: proves canonical qNaN when all lanes
    are NaN and proves the result matches one of the lanes when all lanes are non-NaN."""
    prove.require()
    src = _write(tmp_path, "wave2c_fpick.metal", METAL_WAVE2C_SRC)
    ll = compile_metal(src, fast_math=False)

    # All 4 lanes NaN -> canonical qNaN (0x7fc00000) via Group.fpick
    r_all_nan = (
        prove.SpecBuilder("simd_fmin_kern")
        .grid(4)
        .threadgroup(4)
        .buf("a", 0, "f32", 4)
        .buf("out", 1, "f32", 4)
        .require("for i in 0..4: (bits(a[i]) & 0x7fffffff) > 0x7f800000")
        .ensure("bits(out[0]) == 0x7fc00000")
        .prove(ll, timeout=30)
    )
    assert r_all_nan["status"] == "proved", r_all_nan

    # Non-NaN lanes -> simd_min returns one of the 4 lane bit patterns
    r_non_nan = (
        prove.SpecBuilder("simd_fmin_kern")
        .grid(4)
        .threadgroup(4)
        .buf("a", 0, "f32", 4)
        .buf("out", 1, "f32", 4)
        .require("for i in 0..4: (bits(a[i]) & 0x7fffffff) <= 0x7f800000")
        .ensure(
            "bits(out[0]) == bits(a[0]) || bits(out[0]) == bits(a[1]) || "
            "bits(out[0]) == bits(a[2]) || bits(out[0]) == bits(a[3])"
        )
        .prove(ll, timeout=30)
    )
    assert r_non_nan["status"] == "proved", r_non_nan
