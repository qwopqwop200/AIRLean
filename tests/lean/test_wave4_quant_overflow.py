"""Wave 4 regression tests for:
- `AIRLean.Sem.QuantFormat` (UE4M3, OCP FP6 E2M3/E3M2, QuantBlockSpec)
- `AIRLean.Prove.BlockPack` (multi-byte split-plane bit extraction: Q3_K, Q5_K, Q6_K, IQ4_XS, TQ1_0)
- `AIRLean.Prove.RepackRoundtrip` (weight-repacking roundtrip & simdgroup lane bijection)
- `AIRLean.Verdict.TileMaskLint` (static padded-tile `0 * NaN` guard linter, strictly SUSPECT)
- `AIRLean.Overflow.WidthGuard` (32/64-bit sibling kernel `numel` vs `maxReachableOffset` guard)
- `airlean.fuzz.overflow_synth` (closed-loop `as_strided` probe synthesizer)
- `airlean.targets.ggml_tail_audit` (quantized tail-block audit matrix generator)
"""
from __future__ import annotations

import json
import re
import subprocess
from pathlib import Path

import pytest

from airlean.fuzz import overflow_synth
from airlean.targets import ggml_tail_audit

REPO_ROOT = Path(__file__).resolve().parents[2]
LEAN_DIR = REPO_ROOT / "lean"

WAVE4_LEAN_MODULES = [
    "AIRLean.Sem.QuantFormat",
    "AIRLean.Prove.BlockPack",
    "AIRLean.Prove.RepackRoundtrip",
    "AIRLean.Verdict.TileMaskLint",
    "AIRLean.Overflow.WidthGuard",
]

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def _build_wave4_lean_once() -> None:
    r = subprocess.run(
        ["lake", "build", *WAVE4_LEAN_MODULES],
        cwd=LEAN_DIR,
        capture_output=True,
        text=True,
        timeout=300,
    )
    assert r.returncode == 0, r.stdout + "\n" + r.stderr


@pytest.fixture(scope="module")
def wave4_lean_built() -> None:
    _build_wave4_lean_once()


def _run_lean_stdin(snippet: str) -> str:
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


def _parse_axioms_output(stdout: str) -> dict[str, set[str]]:
    """Parse `#print axioms <name>` output (including multi-line wrapped lists) into `{thm: {axiom}}`."""
    out: dict[str, set[str]] = {}
    for m in re.finditer(r"'([^']+)' does not depend on any axioms", stdout):
        out[m.group(1)] = set()
    for m in re.finditer(r"'([^']+)' depends on axioms: \[([^\]]*)\]", stdout):
        axs = {a.strip() for a in m.group(2).split(",") if a.strip()}
        out[m.group(1)] = axs
    return out


# ---------------------------------------------------------------------------
# 1. Lean compilation, forbidden-construct scan, and standard-3 axiom audit
# ---------------------------------------------------------------------------


@pytest.mark.lean
def test_wave4_lean_forbidden_clean():
    """All 5 Wave 4 Lean modules must pass `scripts/lean_forbidden.py` cleanly and contain zero `partial def`."""
    r = subprocess.run(
        ["python3", str(REPO_ROOT / "scripts" / "lean_forbidden.py"), str(LEAN_DIR)],
        cwd=REPO_ROOT,
        capture_output=True,
        text=True,
        timeout=60,
    )
    assert r.returncode == 0, r.stdout + "\n" + r.stderr
    for mod in WAVE4_LEAN_MODULES:
        src = (LEAN_DIR / (mod.replace(".", "/") + ".lean")).read_text(encoding="utf-8")
        assert not re.search(r"(?m)^\s*(?:private\s+)?partial\s+def\b", src), f"partial def in {mod}"


@pytest.mark.lean
def test_wave4_lean_axioms_standard_only(wave4_lean_built):
    """Every Wave 4 headline theorem must depend ONLY on the standard 3 axioms
    (`propext`, `Classical.choice`, `Quot.sound`) — never `sorryAx` or `Lean.ofReduceBool`."""
    theorems = [
        "AIRLean.Sem.QuantFormat.fp8UE4M3_nonnan",
        "AIRLean.Sem.QuantFormat.fp8UE4M3_nonneg",
        "AIRLean.Sem.QuantFormat.fp8UE4M3_finite",
        "AIRLean.Sem.QuantFormat.fp8UE4M3_roundtrip",
        "AIRLean.Sem.QuantFormat.fp6E2M3_nonnan",
        "AIRLean.Sem.QuantFormat.fp6E3M2_nonnan",
        "AIRLean.Sem.QuantFormat.ue4m3_vs_e4m3_differs_on_high_bit",
        "AIRLean.Sem.QuantFormat.quantFormat_scale_zero_preserves_zero",
        "AIRLean.Prove.BlockPack.disjointSlices_recombine_sound",
        "AIRLean.Prove.BlockPack.splitSlices_compositional_eq",
        "AIRLean.Prove.BlockPack.q6k_split_disjoint",
        "AIRLean.Prove.BlockPack.q5k_split_disjoint",
        "AIRLean.Prove.BlockPack.q3k_split_disjoint",
        "AIRLean.Prove.BlockPack.tq1_0_decode_range",
        "AIRLean.Prove.BlockPack.tq1_0_roundtrip",
        "AIRLean.Prove.RepackRoundtrip.checkRepackRoundtrip_sound",
        "AIRLean.Prove.RepackRoundtrip.checkLaneBijection_injective",
        "AIRLean.Prove.RepackRoundtrip.repack_counterexample_valid",
        "AIRLean.Prove.RepackRoundtrip.lane_collision_valid",
        "AIRLean.Verdict.TileMaskLint.tileMaskLint_never_definite",
        "AIRLean.Verdict.TileMaskLint.tileMaskLint_sound_dataflow",
        "AIRLean.Overflow.WidthGuard.widthGuard_witness_sound",
        "AIRLean.Overflow.WidthGuard.widthGuard_witness_sound_i32",
        "AIRLean.Overflow.WidthGuard.contiguous_never_exceeds_numel_stride",
        "AIRLean.Overflow.WidthGuard.empty_shape_never_witness",
    ]
    imports = "\n".join(f"import {m}" for m in WAVE4_LEAN_MODULES)
    prints = "\n".join(f"#print axioms {t}" for t in theorems)
    out = _run_lean_stdin(f"{imports}\n{prints}\n")
    parsed = _parse_axioms_output(out)
    for thm in theorems:
        assert thm in parsed, f"missing #print axioms output for {thm}:\n{out}"
        extra = parsed[thm] - ALLOWED_AXIOMS
        assert not extra, f"{thm} uses disallowed axioms {extra}: {parsed[thm]}"


# ---------------------------------------------------------------------------
# 2. Buggy vs Fixed Pairs in Lean (UE4M3, Q6_K, RepackRoundtrip, TileMaskLint, WidthGuard)
# ---------------------------------------------------------------------------


@pytest.mark.lean
def test_ue4m3_vs_e4m3_buggy_fixed_and_fp6(wave4_lean_built):
    """Buggy signed `E4M3` decoder negates/NaNs high-bit NVFP4 scale bytes (`0x80..0xFF` & `0x7F`),
    whereas fixed unsigned `UE4M3` stays non-negative and finite; OCP FP6 E2M3/E3M2 hit exact max."""
    snippet = """
import AIRLean.Sem.QuantFormat

open AIRLean.Sem.QuantFormat AIRLean.Sem.PackedFloat AIRLean.Sem

#eval do
  -- Buggy signed E4M3 vs Fixed unsigned UE4M3 on high-bit scale byte 0xB8 (-1.0 vs +1.0)
  let buggyNeg := fp8E4M3ToF32 0xB8    -- 0xBF800000 (-1.0)
  let fixedPos := fp8UE4M3ToF32 0xB8   -- 0x3F800000 (+1.0)
  let pairDiff := (buggyNeg == 0xBF800000) && (fixedPos == 0x3F800000)

  -- 0x7F: signed E4M3FN yields NaN (0x7FC00000); UE4M3 yields finite 480.0 (0x43F00000)
  let nanVsFinite := AIRLean.Sem.Float.isNaN .float (fp8E4M3ToF32 0x7F) &&
    !AIRLean.Sem.Float.isNaN .float (fp8UE4M3ToF32 0x7F) && (fp8UE4M3ToF32 0x7F == 0x43F00000)

  -- OCP FP6 exact max finite values: E2M3 max = +7.5 (0x40F00000), E3M2 max = +28.0 (0x41E00000)
  let fp6Exact := (fp6E2M3ToF32 0x1F == 0x40F00000) && (fp6E3M2ToF32 0x1F == 0x41E00000) &&
                  (fp6E2M3ToF32 0x3F == 0xC0F00000) && (fp6E3M2ToF32 0x3F == 0xC1E00000)

  -- Zero scale preserves zero for NVFP4 2-tier and affine specs
  let zeroOk := AIRLean.Sem.Float.isZero .float (dequantF32 nvfp4Spec 0x40400000 0 0x3F800000 0x3F800000 0) &&
                AIRLean.Sem.Float.isZero .float (dequantF32 affineSubZpQ4Spec 0x40400000 0 0 0 0)

  IO.println s!"QUANT:{pairDiff},{nanVsFinite},{fp6Exact},{zeroOk}"
"""
    out = _run_lean_stdin(snippet)
    assert "QUANT:true,true,true,true" in out, out


@pytest.mark.lean
def test_q6k_split_plane_buggy_vs_fixed(wave4_lean_built):
    """Fixed `Q6_K` 4+2 split passes `slicesDisjoint` and OR == ADD, while a buggy overlapping
    shift (`dstShift = 3` colliding on bit 3) is rejected by `slicesDisjoint` and OR != ADD."""
    snippet = """
import AIRLean.Prove.BlockPack

open AIRLean.Prove.BlockPack

#eval do
  -- Fixed Q6_K elem 0: low 4 bits from byte 0 [0..4) @ shift 0, high 2 bits from byte 128 [0..2) @ shift 4
  let fixedQ6 := q6kSplit 0
  let fixedDisj := slicesDisjoint fixedQ6.slices 6
  let mut blk := Array.replicate 192 (0 : UInt8)
  blk := blk.set! 0 0x0F   -- low nibble = 15 (0b1111)
  blk := blk.set! 128 0x03 -- high 2 bits = 3 (0b11)
  let fixedOr := evalSlicesOr fixedQ6.slices blk 6
  let fixedAdd := evalSlicesAdd fixedQ6.slices blk 6
  let fixedEq := (fixedOr == fixedAdd) && (fixedOr.toNat == 63) && (fixedQ6.evalSigned blk == 31)

  -- Buggy Q6_K elem 0: high 2 bits mistakenly shifted by 3 instead of 4 (overlaps bit 3!)
  let buggySlices : List FieldSlice := [
    { byteIdx := 0, bitLo := 0, bitHi := 4, dstShift := 0 },
    { byteIdx := 128, bitLo := 0, bitHi := 2, dstShift := 3 }
  ]
  let buggyRejected := !slicesDisjoint buggySlices 6
  let buggyOrNeAdd := evalSlicesOr buggySlices blk 6 != evalSlicesAdd buggySlices blk 6

  -- TQ1_0 base-3 trit roundtrip check
  let tqOk := (decodeTQ1_0Trits 0 == [-1, -1, -1, -1, -1]) &&
              (decodeTQ1_0Trits 121 == [0, 0, 0, 0, 0]) &&
              (decodeTQ1_0Trits 242 == [1, 1, 1, 1, 1]) &&
              (encodeTQ1_0Trits (decodeTQ1_0Trits 173) == 173)

  IO.println s!"PACK:{fixedDisj},{fixedEq},{buggyRejected},{buggyOrNeAdd},{tqOk}"
"""
    out = _run_lean_stdin(snippet)
    assert "PACK:true,true,true,true,true" in out, out


@pytest.mark.lean
def test_repack_roundtrip_buggy_vs_fixed(wave4_lean_built):
    """Fixed 32-lane SIMD 4-bit layout passes roundtrip & bijection; buggy mask layout emits a
    concrete `RepackWitness` at `w = 8`, and colliding lane layout emits a `LaneCollisionWitness`."""
    snippet = """
import AIRLean.Prove.RepackRoundtrip

open AIRLean.Prove.RepackRoundtrip

#eval do
  let fixedOk := checkRepackRoundtrip validSimd4BitLayout && checkLaneBijection validSimd4BitLayout
  let buggyWitOk := match findRepackCounterexample buggyMaskSimd4BitLayout with
    | some wit => wit.w == 8 && wit.unpacked == 0 && wit.unpacked != wit.w
    | none => false
  let collideWitOk := match findLaneCollision collidingSimd4BitLayout with
    | some wit => (wit.lane1 != wit.lane2 || wit.elem1 != wit.elem2) &&
                  collidingSimd4BitLayout.laneMap wit.lane1 wit.elem1 == wit.slot &&
                  collidingSimd4BitLayout.laneMap wit.lane2 wit.elem2 == wit.slot
    | none => false
  let buggyFlags := !checkRepackRoundtrip buggyMaskSimd4BitLayout &&
                    !checkLaneBijection collidingSimd4BitLayout
  IO.println s!"REPACK:{fixedOk},{buggyWitOk},{collideWitOk},{buggyFlags}"
"""
    out = _run_lean_stdin(snippet)
    assert "REPACK:true,true,true,true" in out, out


@pytest.mark.lean
def test_tile_mask_lint_buggy_vs_fixed(wave4_lean_built):
    """Buggy AIR kernel with unguarded tile-load -> `fmul` emits a strictly `SUSPECT` lead,
    while fixed AIR kernel with post-multiply `select(inBounds, prod, +0.0)` emits zero leads."""
    snippet = """
import AIRLean.Verdict.TileMaskLint

open AIRLean.IR AIRLean.Verdict.TileMaskLint

def buggyFn : Function :=
  { name := "tile_matmul_buggy"
    ret := .void
    params := [
      { ty := .ptr (.float .float) 1, name := "p" },
      { ty := .float .float, name := "mask_zero" }
    ]
    blocks := #[{
      label := "entry"
      instrs := #[
        { res := some "ld", ty := .float .float,
          op := .load (.float .float) (.local "p" (.ptr (.float .float) 1)) (some 4),
          line := 10 },
        { res := some "prod", ty := .float .float,
          op := .bin .fmul (.local "ld" (.float .float)) (.local "mask_zero" (.float .float)),
          line := 11 },
        { res := none, ty := .void, op := .ret none, line := 12 }
      ]
    }] }

def fixedFn : Function :=
  { name := "tile_matmul_fixed"
    ret := .void
    params := [
      { ty := .ptr (.float .float) 1, name := "p" },
      { ty := .float .float, name := "mask_zero" },
      { ty := .int 1, name := "in_bounds" }
    ]
    blocks := #[{
      label := "entry"
      instrs := #[
        { res := some "ld", ty := .float .float,
          op := .load (.float .float) (.local "p" (.ptr (.float .float) 1)) (some 4),
          line := 20 },
        { res := some "prod", ty := .float .float,
          op := .bin .fmul (.local "ld" (.float .float)) (.local "mask_zero" (.float .float)),
          line := 21 },
        { res := some "safe", ty := .float .float,
          op := .select (.local "in_bounds" (.int 1))
                        (.local "prod" (.float .float))
                        (.float (.float .float) 0),
          line := 22 },
        { res := none, ty := .void, op := .ret none, line := 23 }
      ]
    }] }

#eval do
  let buggyLeads := ofFunction buggyFn
  let fixedLeads := ofFunction fixedFn
  let buggyOk := match buggyLeads with
    | [x] => x.tier == "suspect" && x.tier != "definite" && x.line == 11 && x.loadLine == 10 &&
             x.mulRes == "prod" && x.loadRes == "ld" && x.opKind == MulOpKind.fmul
    | _ => false
  let fixedOk := fixedLeads.isEmpty
  IO.println s!"TILEMASK:{buggyOk},{fixedOk}"
"""
    out = _run_lean_stdin(snippet)
    assert "TILEMASK:true,true" in out, out


@pytest.mark.lean
def test_width_guard_buggy_vs_fixed(wave4_lean_built):
    """Buggy MLX #3836 strided view (`dims=[2], strides=[2^30+1], elemBytes=2`) bypasses
    `numel <= INT32_MAX` and yields a valid `WidthGuardWitness`; fixed contiguous view,
    zero-dim empty shape, and bounded strided view return `none`."""
    snippet = """
import AIRLean.Overflow.WidthGuard

open AIRLean.Overflow.WidthGuard

#eval do
  -- Buggy: numel = 2 <= INT32_MAX, maxReachableOffset = (2^30 + 1) * 2 = 2147483650 > INT32_MAX
  let buggyShape : StridedShape := { dims := [2], strides := [1073741825], elemBytes := 2 }
  let buggyHit := match checkWidthGuard buggyShape int32Max .i32 with
    | some w => w.numelVal == 2 && w.maxOffsetBytes == 2147483650 &&
                w.numelVal ≤ int32Max && w.maxOffsetBytes > int32Max
    | none => false

  -- Fixed contiguous shape with same dims=[2] has strides=[1], maxOffset=2 <= INT32_MAX
  let fixedContig : StridedShape :=
    { dims := [1024, 1024], strides := contiguousStrides [1024, 1024], elemBytes := 2 }
  let fixedClean := (checkWidthGuard fixedContig int32Max .i32).isNone

  -- Zero-dim empty shape with huge stride must NOT emit a false positive
  let emptyShape : StridedShape := { dims := [0, 4], strides := [1073741825, 1], elemBytes := 2 }
  let emptyClean := (checkWidthGuard emptyShape int32Max .i32).isNone

  -- Synthesized witness for UINT32_MAX with f32 (elemBytes = 4)
  let synthU32Ok := match synthesizeWidthGuardWitness int32Max 4 .u32 with
    | some w => w.numelVal == 2 && w.maxOffsetBytes > uint32Max
    | none => false

  IO.println s!"WIDTHGUARD:{buggyHit},{fixedClean},{emptyClean},{synthU32Ok}"
"""
    out = _run_lean_stdin(snippet)
    assert "WIDTHGUARD:true,true,true,true" in out, out


# ---------------------------------------------------------------------------
# 3. Python Unit Tests: `airlean.fuzz.overflow_synth`
# ---------------------------------------------------------------------------


def test_overflow_synth_edge_probes_all_families_valid():
    """`synth_edge_probes` generates valid probes across all 5 required families (zero_dim,
    one_elem, prime_stride, gt_2gib_strided, negative_stride) with zero FP on empty/1-elem."""
    probes = overflow_synth.synth_edge_probes(dtype="float16", limit=overflow_synth.INT32_MAX)
    families = {p.family for p in probes}
    assert {"zero_dim", "one_elem", "prime_stride", "gt_2gib_strided", "negative_stride"} <= families

    for p in probes:
        assert overflow_synth.validate_probe(p), f"invalid probe: {p}"
        if p.family in ("zero_dim", "one_elem"):
            assert not p.expects_overflow
            assert p.max_offset_bytes == 0
        else:
            assert p.expects_overflow
            assert p.numel_val <= overflow_synth.INT32_MAX
            assert p.max_offset_bytes > overflow_synth.INT32_MAX
            assert p.control_max_offset_bytes <= overflow_synth.INT32_MAX


def test_overflow_synth_from_width_guard_witness():
    """Mapping a `WidthGuard` JSON witness produces valid exact + prime-stride paired probes."""
    witness = {
        "source": "width-guard",
        "dims": [2, 8],
        "strides": [1073741825, 1],
        "elem_bytes": 2,
        "numel_limit": overflow_synth.INT32_MAX,
        "offset_limit": "int32",
        "wrap_site": "mlx_3836_strided_copy",
    }
    probes = overflow_synth.synth_from_wrap_witness(witness, dtype="float16", max_gb=4.5)
    assert len(probes) == 2
    assert {p.family for p in probes} == {"witness_exact", "prime_stride"}
    for p in probes:
        assert overflow_synth.validate_probe(p)
        assert p.expects_overflow
        assert p.max_offset_bytes > overflow_synth.INT32_MAX
        assert p.control_max_offset_bytes <= overflow_synth.INT32_MAX


def test_overflow_synth_empty_witness_no_false_positive():
    """A zero-dim witness dictionary must synthesize a non-overflow probe (FP guard)."""
    witness = {
        "dims": [0, 4],
        "strides": [1073741825, 1],
        "elem_bytes": 2,
        "offset_limit": "int32",
    }
    probes = overflow_synth.synth_from_wrap_witness(witness)
    assert len(probes) == 1
    assert not probes[0].expects_overflow
    assert probes[0].max_offset_bytes == 0
    assert overflow_synth.validate_probe(probes[0])


# ---------------------------------------------------------------------------
# 4. Python Unit Tests: `airlean.targets.ggml_tail_audit`
# ---------------------------------------------------------------------------


def test_ggml_tail_audit_matrix_covers_all_formats_and_patterns():
    """Matrix covers all 6 required quant formats (`Q4_K`, `Q6_K`, `IQ4_XS`, `IQ2_XXS`, `Q8_0`,
    `NVFP4`) and emits `ne01 = k * stride + 1` and `ne00 = QK_K + 32` cases."""
    cases = ggml_tail_audit.generate_tail_cases()
    summary = ggml_tail_audit.generate_matrix_summary(cases)

    expected_formats = {"Q4_K", "Q6_K", "IQ4_XS", "IQ2_XXS", "Q8_0", "NVFP4"}
    assert set(summary["by_format"].keys()) == expected_formats
    assert summary["total_cases"] > 0

    for fmt in expected_formats:
        fmt_cases = [c for c in cases if c.quant_type == fmt]
        # Must include odd-row tails ne01 = k * stride + 1
        assert any(c.tail_kind == "odd_row_tail" and (c.ne01 % c.tile_stride == 1) for c in fmt_cases), fmt
        # Must include ne00 = QK_K + 32 (= 288)
        k288 = [c for c in fmt_cases if c.ne00 == ggml_tail_audit.QK_K + 32]
        assert k288, f"missing ne00=QK_K+32 for {fmt}"
        spec = ggml_tail_audit.QUANT_SPECS[fmt]
        for c in k288:
            assert c.k_aligned == ((288 % spec.qk) == 0)

    # JSONL serialization roundtrip
    lines = ggml_tail_audit.to_jsonl(cases[:5]).splitlines()
    assert len(lines) == 5
    parsed = [json.loads(ln) for ln in lines]
    assert all("quant_type" in row and "ne00" in row and "ne01" in row for row in parsed)


def test_ggml_tail_audit_aligned_k_only_filter():
    """`include_unaligned_k=False` excludes `ne00=288` for 256-elem K-quants while keeping it for
    `Q8_0` (`qk=32`) and `NVFP4` (`qk=16`)."""
    cases = ggml_tail_audit.generate_tail_cases(include_unaligned_k=False)
    assert all(c.k_aligned for c in cases)
    assert any(c.quant_type == "Q8_0" and c.ne00 == 288 for c in cases)
    assert any(c.quant_type == "NVFP4" and c.ne00 == 288 for c in cases)
    assert not any(c.quant_type == "Q6_K" and c.ne00 == 288 for c in cases)
