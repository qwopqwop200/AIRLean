"""Wave 4A regression tests for `AIRLean.Prove.TensorBridge`:
- Apple9 8x8 cooperative tensor coordinates (all 64 `(lane, elem)` pairs distinct in `[0, 8)^2`),
- Apple10/11 NAX 16x16 cooperative tensor coordinates (all 256 pairs distinct when verified;
  unverified NAX fails closed with `.error "unverified NAX cooperative layout"`),
- Block-scaled FP4/FP8 scale-replica verification (`scaleReplicaObls` identical-node fast path,
  symbolic mismatch detection, and `PackedFloat` UE8M0 / E2M1 / E4M3 / E5M2 decoding),
- Symbolic `symTileLoad` / `symMatmul2dTile` lowering preserving `Dag.wfB = true`, emitting
  `TensorLayout` bounds obligations, and matching concrete fp32 matmul evaluation.
"""
from __future__ import annotations

import subprocess
from pathlib import Path

import pytest
from conftest import lean_bin

LEAN_DIR = Path(__file__).resolve().parents[2] / "lean"

pytestmark = pytest.mark.lean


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


def test_coop_coords_apple9_nax_distinct_and_unverified_fail_closed():
    """Apple9 8x8 covers 64 distinct cells in `[0, 8)^2`, verified NAX 16x16 covers 256 distinct
    cells in `[0, 16)^2`, and unverified NAX fails closed for every `(lane, elem)`."""
    snippet = """
import AIRLean.Prove.TensorBridge

open AIRLean.Prove.TensorBridge AIRLean.Sem.Tensor

#eval do
  -- 1. Apple9 8x8: all 32 * 2 = 64 (lane, elem) pairs succeed, stay in [0, 8)^2, and are distinct
  let mut a9Coords : List (Nat × Nat) := []
  let mut a9AllOk := true
  let mut a9InBounds := true
  for lane in [0:32] do
    for elem in [0:2] do
      match resolveCoopCoord .apple9_8x8 lane elem with
      | .ok (r, c) =>
        a9Coords := (r, c) :: a9Coords
        if !(r < 8 && c < 8) then a9InBounds := false
      | .error _ => a9AllOk := false
  let a9Distinct := a9Coords.eraseDups.length == 64
  let a9OobErr :=
    match resolveCoopCoord .apple9_8x8 32 0, resolveCoopCoord .apple9_8x8 0 2 with
    | .error _, .error _ => true
    | _, _ => false

  -- 2. NAX 16x16 verified: all 32 * 8 = 256 pairs succeed, stay in [0, 16)^2, and are distinct
  let mut naxCoords : List (Nat × Nat) := []
  let mut naxAllOk := true
  let mut naxInBounds := true
  for lane in [0:32] do
    for elem in [0:8] do
      match resolveCoopCoord (.nax_16x16 true) lane elem with
      | .ok (r, c) =>
        naxCoords := (r, c) :: naxCoords
        if !(r < 16 && c < 16) then naxInBounds := false
      | .error _ => naxAllOk := false
  let naxDistinct := naxCoords.eraseDups.length == 256
  let naxOobErr :=
    match resolveCoopCoord (.nax_16x16 true) 32 0, resolveCoopCoord (.nax_16x16 true) 0 8 with
    | .error _, .error _ => true
    | _, _ => false

  -- 3. NAX 16x16 unverified: EVERY (lane, elem) fails closed with exact error message
  let mut unverifiedAllErr := true
  for lane in [0:32] do
    for elem in [0:8] do
      match resolveCoopCoord (.nax_16x16 false) lane elem with
      | .error "unverified NAX cooperative layout" => pure ()
      | _ => unverifiedAllErr := false

  -- 4. LayoutMode bridge: unmeasuredNax maps to fail-closed .nax_16x16 false
  let modeBridgeOk :=
    CoopMode.ofLayoutMode .tile8 == CoopMode.apple9_8x8 &&
    CoopMode.ofLayoutMode .tile16Nax == CoopMode.nax_16x16 true &&
    CoopMode.ofLayoutMode .unmeasuredNax == CoopMode.nax_16x16 false

  IO.println s!"RESULT:{a9AllOk},{a9InBounds},{a9Distinct},{a9OobErr},{naxAllOk},{naxInBounds},{naxDistinct},{naxOobErr},{unverifiedAllErr},{modeBridgeOk}"
"""
    out = _run_lean_stdin(snippet)
    assert "RESULT:true,true,true,true,true,true,true,true,true,true" in out, out


def test_scale_replica_obls_fast_path_mismatch_and_packed_decode():
    """`scaleReplicaObls` fast-paths identical DAG nodes to `(d, .imm 1)` without allocating nodes,
    detects concrete and symbolic scale-replica mismatches under `Dag.evalV`, and decodes OCP
    UE8M0 / FP4 E2M1 / FP8 E4M3 / FP8 E5M2 bit-exactly via `Sem.PackedFloat`."""
    snippet = """
import AIRLean.Prove.TensorBridge

open AIRLean.Prove AIRLean.Prove.TensorBridge AIRLean.Symb AIRLean.Sem.Group

#eval do
  -- 1. Fast path: 4 identical symbolic DAG nodes allocate 0 new nodes and return .imm 1
  let d0 : Dag := {}
  let (d0, s0) := d0.inputByte ⟨1, 7, 0⟩
  let (dFast, oblFast) := scaleReplicaObls d0 [s0, s0, s0, s0] 8
  let fastPathOk := dFast.nodes.size == d0.nodes.size && oblFast == Arg.imm 1 && dFast.wfB

  -- 2. Empty and singleton replica lists fold to (d, .imm 1)
  let (dEmpty, oblEmpty) := scaleReplicaObls d0 [] 8
  let (dSingle, oblSingle) := scaleReplicaObls d0 [s0] 8
  let trivialOk :=
    dEmpty.nodes.size == d0.nodes.size && oblEmpty == Arg.imm 1 &&
    dSingle.nodes.size == d0.nodes.size && oblSingle == Arg.imm 1

  -- 3. Concrete matching vs mismatched 4-way scale replicas
  let (_, oblConcMatch) := scaleReplicaObls d0 [.imm 0x7F, .imm 0x7F, .imm 0x7F, .imm 0x7F] 8
  let (_, oblConcDiff) := scaleReplicaObls d0 [.imm 0x7F, .imm 0x7F, .imm 0x80, .imm 0x7F] 8
  let concOk := oblConcMatch == Arg.imm 1 && oblConcDiff == Arg.imm 0

  -- 4. Symbolic 4-lane scale replicas: holds when all 4 bytes match, fails on 1-lane mismatch
  let (dSym, s1) := d0.inputByte ⟨1, 7, 1⟩
  let (dSym, s2) := dSym.inputByte ⟨1, 7, 2⟩
  let (dSym, s3) := dSym.inputByte ⟨1, 7, 3⟩
  let (dSym, oblSym) := scaleReplicaObls dSym [s0, s1, s2, s3] 8
  let symWf := dSym.wfB

  let memSame : Loc → UInt8 := fun l =>
    if l.space == 1 && l.alloc == 7 && l.off < 4 then 0x7F else 0
  let memDiff : Loc → UInt8 := fun l =>
    if l.space == 1 && l.alloc == 7 then
      if l.off == 2 then 0x80 else 0x7F
    else 0
  let vSame := dSym.evalV memSame memSame
  let vDiff := dSym.evalV memDiff memDiff
  let symMatchHolds := (oblSym.val vSame 1).getLsbD 0 == true
  let symMismatchFails := (oblSym.val vDiff 1).getLsbD 0 == false

  -- 5. PackedFloat decoders + block-scaled multiply (FP4 1.5 * UE8M0 2.0 = 3.0f = 0x40400000)
  let decOk :=
    decodeUE8M0 127 == 0x3f800000 &&
    decodeUE8M0 128 == 0x40000000 &&
    decodeUE8M0 255 == 0x7fc00000 &&
    decodeFP4E2M1 0x3 == 0x3fc00000 &&
    decodeFP8E4M3 0x38 == 0x3f800000 &&
    decodeFP8E5M2 0x3c == 0x3f800000
  let (dScaled, scaledArg) := symDecodeBlockScaled dSym .e2m1 0x3 128 true
  let scaledOk := dScaled.wfB && scaledArg == Arg.imm 0x40400000

  IO.println s!"RESULT:{fastPathOk},{trivialOk},{concOk},{symWf},{symMatchHolds},{symMismatchFails},{decOk},{scaledOk}"
"""
    out = _run_lean_stdin(snippet)
    assert "RESULT:true,true,true,true,true,true,true,true" in out, out


def test_sym_matmul2d_tile_wfB_bounds_and_concrete_eval():
    """`symMatmul2dTile` produces well-formed (`Dag.wfB = true`) DAGs for `f32` and `f16` tiles
    (both `.mmaFma32` and `.fma`), emits `.imm 1` bounds obligations for in-bounds slices and
    `.imm 0` for out-of-bounds slices, fails closed on unverified NAX, and evaluates bit-exact
    fp32 matmul results under `Dag.evalV`."""
    snippet = """
import AIRLean.Prove.TensorBridge

open AIRLean.Prove AIRLean.Prove.TensorBridge AIRLean.Symb AIRLean.Sem.Group
open AIRLean.Sem.Tensor AIRLean.Sem.TensorProof

private def putU32LE (baseOff : Nat) (word : UInt32) (off : Nat) : Option UInt8 :=
  if baseOff ≤ off && off < baseOff + 4 then
    let sh := (off - baseOff) * 8
    some (UInt8.ofNat ((word.toNat >>> sh) &&& 0xFF))
  else none

#eval do
  -- 1. In-bounds 4x4x4 f32 tile using .mmaFma32
  let layout4x4 : TensorLayout := { ext := [4, 4], strides := [1, 4] }
  let sliceA : TileSlice := { space := 1, alloc := 1, baseByte := 0, layout := layout4x4, dt := .f32 }
  let sliceB : TileSlice := { space := 1, alloc := 2, baseByte := 0, layout := layout4x4, dt := .f32 }
  let resF32 := symMatmul2dTile {} 4 4 4 sliceA sliceB none true true
  let f32Ok :=
    resF32.dag.wfB &&
    resF32.boundsObl == Arg.imm 1 &&
    resF32.out.size == 4 &&
    resF32.out.all (fun row => row.size == 4)

  -- 2. In-bounds 2x2x2 f16 tile with accumulator C and transposed B using .fma
  let layout4x4f16 : TensorLayout := { ext := [4, 4], strides := [1, 4] }
  let sliceAf16 : TileSlice := { space := 1, alloc := 3, baseByte := 0, layout := layout4x4f16, dt := .f16 }
  let sliceBf16 : TileSlice := { space := 1, alloc := 4, baseByte := 0, layout := layout4x4f16, dt := .f16, trans := true }
  let sliceCf32 : TileSlice := { space := 1, alloc := 5, baseByte := 0, layout := layout4x4, dt := .f32 }
  let resF16 := symMatmul2dTile {} 2 2 2 sliceAf16 sliceBf16 (some sliceCf32) true false
  let f16Ok :=
    resF16.dag.wfB &&
    resF16.boundsObl == Arg.imm 1 &&
    resF16.out.size == 2 &&
    resF16.out.all (fun row => row.size == 2)

  -- 3. Out-of-bounds slice fails closed with boundsObl == Arg.imm 0 while keeping dag.wfB == true
  let oobSlice : TileSlice := { space := 1, alloc := 1, baseByte := 0, layout := layout4x4, dt := .f32, row0 := 2 }
  let resOob := symMatmul2dTile {} 4 4 4 oobSlice sliceB
  let oobOk := resOob.dag.wfB && resOob.boundsObl == Arg.imm 0

  -- 4. Cooperative-mode gated matmul fails closed on unverified NAX and succeeds on Apple9 / verified NAX
  let coopGateOk :=
    match symMatmul2dTileCoop (.nax_16x16 false) {} 2 2 2 sliceA sliceB,
          symMatmul2dTileCoop .apple9_8x8 {} 2 2 2 sliceA sliceB,
          symMatmul2dTileCoop (.nax_16x16 true) {} 2 2 2 sliceA sliceB with
    | .error "unverified NAX cooperative layout", .ok r1, .ok r2 => r1.dag.wfB && r2.dag.wfB
    | _, _, _ => false

  -- 5. Concrete 2x2x2 f32 matmul check via Dag.evalV:
  --    A = [[1.0, 2.0], [3.0, 4.0]], B = [[1.0, 0.0], [0.0, 2.0]]
  --    Expected A * B = [[1.0, 4.0], [3.0, 8.0]]
  --    (0x3f800000, 0x40800000, 0x40400000, 0x41000000)
  let layout2x2 : TensorLayout := { ext := [2, 2], strides := [1, 2] }
  let sA2 : TileSlice := { space := 1, alloc := 10, baseByte := 0, layout := layout2x2, dt := .f32 }
  let sB2 : TileSlice := { space := 1, alloc := 11, baseByte := 0, layout := layout2x2, dt := .f32 }
  let res2 := symMatmul2dTile {} 2 2 2 sA2 sB2 none true true
  let mem : Loc → UInt8 := fun l =>
    if l.space == 1 && l.alloc == 10 then
      -- row-major [col, row] with strides [1, 2]: (0,0)->0, (0,1)->4, (1,0)->8, (1,1)->12
      (putU32LE 0 0x3f800000 l.off <|>
       putU32LE 4 0x40000000 l.off <|>
       putU32LE 8 0x40400000 l.off <|>
       putU32LE 12 0x40800000 l.off).getD 0
    else if l.space == 1 && l.alloc == 11 then
      (putU32LE 0 0x3f800000 l.off <|>
       putU32LE 4 0x00000000 l.off <|>
       putU32LE 8 0x00000000 l.off <|>
       putU32LE 12 0x40000000 l.off).getD 0
    else 0
  let V := res2.dag.evalV mem mem
  let c00 := ((res2.out[0]!)[0]!.val V 32).toNat
  let c01 := ((res2.out[0]!)[1]!.val V 32).toNat
  let c10 := ((res2.out[1]!)[0]!.val V 32).toNat
  let c11 := ((res2.out[1]!)[1]!.val V 32).toNat
  let evalOk :=
    res2.dag.wfB &&
    c00 == 0x3f800000 && c01 == 0x40800000 &&
    c10 == 0x40400000 && c11 == 0x41000000

  IO.println s!"RESULT:{f32Ok},{f16Ok},{oobOk},{coopGateOk},{evalOk}"
"""
    out = _run_lean_stdin(snippet)
    assert "RESULT:true,true,true,true,true" in out, out


def test_tensor_bridge_headline_theorems_instantiate():
    """Verify all 6 headline theorems of `AIRLean.Prove.TensorBridge` instantiate cleanly."""
    snippet = """
import AIRLean.Prove.TensorBridge

open AIRLean.Prove AIRLean.Prove.TensorBridge AIRLean.Symb AIRLean.Sem.TensorProof

example (lane elem : Nat) :
    resolveCoopCoord (.nax_16x16 false) lane elem = .error "unverified NAX cooperative layout" :=
  resolveCoopCoord_nax_unverified_err lane elem

example {l1 l2 e1 e2 : Nat} {rc : Nat × Nat}
    (h1 : resolveCoopCoord .apple9_8x8 l1 e1 = .ok rc)
    (h2 : resolveCoopCoord .apple9_8x8 l2 e2 = .ok rc) :
    l1 = l2 ∧ e1 = e2 :=
  resolveCoopCoord_apple9_injective h1 h2

example {l1 l2 e1 e2 : Nat} {rc : Nat × Nat}
    (h1 : resolveCoopCoord (.nax_16x16 true) l1 e1 = .ok rc)
    (h2 : resolveCoopCoord (.nax_16x16 true) l2 e2 = .ok rc) :
    l1 = l2 ∧ e1 = e2 :=
  resolveCoopCoord_nax_injective h1 h2

example (d : Dag) (x : Arg) :
    scaleReplicaObls d [x, x, x, x] 8 = (d, .imm 1) :=
  scaleReplicaObls_same_dag d x [x, x, x, x] 8 (by simp)

example {d d' : Dag} {reps : List Arg} {w : Nat} {obl : Arg}
    (h : scaleReplicaObls d reps w = (d', obl))
    {V : Nat → PBV} {m0 mf : AIRLean.Sem.Group.Loc → UInt8}
    (hc : d'.Cons V m0 mf) (hh : holds V obl) :
    ∀ r ∈ reps, r.val V w = (reps.head!).val V w :=
  scaleReplicaObls_sound h hc hh

example {L : TensorLayout} {r c : Nat} {tr : Bool}
    (hstr : PositiveStrided L.ext L.strides)
    (hb : InBounds (tileIndex2d r c tr) L.ext) :
    elemOff (tileIndex2d r c tr) L.strides < spanFrom 1 L.ext L.strides :=
  tileLayout_elemOff_lt_span hstr hb

#eval IO.println "THEOREMS_OK"
"""
    out = _run_lean_stdin(snippet)
    assert "THEOREMS_OK" in out, out
