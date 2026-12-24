import AIRLean.Sem.Tensor
import AIRLean.Sem.TensorProof
import AIRLean.Sem.PackedFloat
import AIRLean.Prove.DagSem

/-!
# Metal 4 Tensor & Cooperative-Tensor Bridge for Prove Mode (`TensorBridge`)

Lifts Metal 4 tensor semantics (`AIRLean.Sem.Tensor`, `AIRLean.Sem.TensorProof`,
`AIRLean.Sem.PackedFloat`) into the prove-mode symbolic DAG (`AIRLean.Prove.DagSem`):

1. **Cooperative tensor coordinate resolution (`CoopMode`, `TileCoord`, `resolveCoopCoord`)**:
   * Apple9 8×8 `simdgroup_matrix` fragments (`Tensor.frag`, 32 lanes × 2 elems = 64 cells).
   * Apple10/11 NAX 16×16 fragments (`Tensor.fragNax`, 32 lanes × 8 elems = 256 cells) gated by a
     hardware-verification flag (`verified : Bool`); unverified NAX (`verified = false`) **fails
     closed** with `Except.error "unverified NAX cooperative layout"`, preserving AIRLean's Zero-FP
     invariant on unverified NAX hardware.
2. **Symbolic tile loading & `matmul2d` tile lowering (`symTileLoad`, `symMatmul2dTile`)**:
   * Loads `M × K` and `K × N` (and optional `M × N` accumulator) tiles from backing
     `TensorLayout` slices into `Dag` input/conversion nodes while emitting `Dag` bounds
     obligations (`TensorProof.elemOff < TensorProof.spanFrom 1`).
   * Lowers symbolic `M × N × K` multiply-accumulate tiles via `Dag.opaque (.mmaFma32 ftz)`
     (or `.fma .float ftz`), preserving `Dag.wfB = true`.
3. **Block-scaled FP4/FP8 scale-replica verification (`scaleReplicaObls`) & `PackedFloat` decoding**:
   * Emits conjunctions of pairwise equality obligations `r₀ = r₁ ∧ ... ∧ r₀ = rₖ` for block-scale
     replicas (e.g., 4 lanes replicating an OCP UE8M0 block scale byte), folding directly to
     `(d, .imm 1)` without allocating DAG nodes when all replicas share the same DAG `Arg`.
   * Exposes bit-exact OCP packed-float decoders (`decodeUE8M0`, `decodeFP4E2M1`, `decodeFP8E4M3`,
     `decodeFP8E5M2`) backed directly by `AIRLean.Sem.PackedFloat`.

## Headline theorems
* `resolveCoopCoord_nax_unverified_err` — `.nax_16x16 false` always fails closed with `.error`.
* `resolveCoopCoord_apple9_injective` — Apple9 8×8 `(lane, elem) ↦ (row, col)` is injective
  (bridging `TensorProof.frag_injective`).
* `resolveCoopCoord_nax_injective` — verified NAX 16×16 `(lane, elem) ↦ (row, col)` is injective
  (bridging `TensorProof.fragNax_injective`).
* `scaleReplicaObls_same_dag` — identical replica DAG nodes fast-path to `(d, .imm 1)`.
* `scaleReplicaObls_sound` — `holds V obl` implies every replica has the exact same `w`-bit value
  as `replicas.head!`.
* `tileLayout_elemOff_lt_span` — bridges `TensorProof.elemOff_lt_span` into symbolic 2D tile
  memory safety.
* `symMatmul2dTileChecked_nax_half_err` — NAX `half` (`f16 × f16 → f32/f16`) fails closed in
  `symMatmul2dTileChecked` instead of lowering to bit-exact sequential `Opq.mmaFma32`.
* `symMatmul2dTileChecked_exact_ok` — verified bit-exact `(lt, rt, dt)` triples in
  `Sem.Tensor.exactTypesFor nax` lower cleanly through `symMatmul2dTileChecked`.
-/

namespace AIRLean.Prove.TensorBridge

open AIRLean.Symb
open AIRLean.Sem
open AIRLean.Sem.Tensor
open AIRLean.Sem.TensorProof
open AIRLean.Sem.PackedFloat
open AIRLean.Prove

/-! ## Cooperative tensor tiling mode & coordinate resolution -/

/-- Cooperative-tensor hardware tiling mode for prove mode:
* `apple9_8x8`: Apple9 8×8 `simdgroup_matrix` tiling (32 lanes × 2 elements per lane).
* `nax_16x16 verified`: Apple10/11 NAX 16×16 tiling (32 lanes × 8 elements per lane);
  when `verified = false`, coordinate resolution fails closed. -/
inductive CoopMode where
  | apple9_8x8
  | nax_16x16 (verified : Bool)
  deriving BEq, Repr, Inhabited

/-- Map `Sem.Tensor.LayoutMode` to `CoopMode`: `.unmeasuredNax` maps to `.nax_16x16 false`
(fail-closed). -/
def CoopMode.ofLayoutMode : Tensor.LayoutMode → CoopMode
  | .tile8 => .apple9_8x8
  | .tile16Nax => .nax_16x16 true
  | .unmeasuredNax => .nax_16x16 false

/-- Tile dimension (height and width of one square cooperative tile) for each mode. -/
def CoopMode.tileDim : CoopMode → Nat
  | .apple9_8x8 => 8
  | .nax_16x16 _ => 16

/-- Elements owned by each SIMD lane in one cooperative tile. -/
def CoopMode.elemsPerLane : CoopMode → Nat
  | .apple9_8x8 => 2
  | .nax_16x16 _ => 8

/-- Logical 2D coordinate `(row, col)` inside a cooperative matrix tile. -/
structure TileCoord where
  row : Nat
  col : Nat
  deriving BEq, DecidableEq, Repr, Inhabited

def TileCoord.toPair (c : TileCoord) : Nat × Nat := (c.row, c.col)
def TileCoord.ofPair (p : Nat × Nat) : TileCoord := ⟨p.1, p.2⟩

/-- Resolve `(lane, elem)` inside one cooperative matrix tile to its `(row, col)` coordinate:
* `.apple9_8x8`: requires `lane < 32`, `elem < 2`; uses `Tensor.frag lane` with pair offset `elem`.
* `.nax_16x16 false`: **fails closed** with `.error "unverified NAX cooperative layout"`.
* `.nax_16x16 true`: requires `lane < 32`, `elem < 8`; uses `Tensor.fragNax lane` with
  `dr = (elem / 4) * 8 ∈ {0, 8}` and `dc = elem % 4 ∈ {0, 1, 2, 3}`. -/
def resolveCoopCoord (mode : CoopMode) (lane elem : Nat) : Except String (Nat × Nat) :=
  match mode with
  | .apple9_8x8 =>
    if lane < 32 ∧ elem < 2 then
      let (fr, fc) := Tensor.frag lane
      .ok (fr, fc + elem)
    else
      .error s!"apple9 8x8 coordinate out of range: lane={lane}, elem={elem}"
  | .nax_16x16 verified =>
    if !verified then
      .error "unverified NAX cooperative layout"
    else if lane < 32 ∧ elem < 8 then
      let (fr, fc) := Tensor.fragNax lane
      let dr := (elem / 4) * 8
      let dc := elem % 4
      .ok (fr + dr, fc + dc)
    else
      .error s!"nax 16x16 coordinate out of range: lane={lane}, elem={elem}"

/-- Resolve `(lane, elem)` directly to a `TileCoord`. -/
def resolveCoopTileCoord (mode : CoopMode) (lane elem : Nat) : Except String TileCoord :=
  (resolveCoopCoord mode lane elem).map TileCoord.ofPair

/-- **Fail-closed NAX gate**: unverified NAX cooperative layouts always return `.error`. -/
theorem resolveCoopCoord_nax_unverified_err (lane elem : Nat) :
    resolveCoopCoord (.nax_16x16 false) lane elem =
      .error "unverified NAX cooperative layout" := rfl

/-- Every successful Apple9 8×8 resolution satisfies `lane < 32`, `elem < 2`, and lands in
`[0, 8) × [0, 8)`. -/
theorem resolveCoopCoord_apple9_bounds {lane elem : Nat} {rc : Nat × Nat}
    (h : resolveCoopCoord .apple9_8x8 lane elem = .ok rc) :
    lane < 32 ∧ elem < 2 ∧ rc.1 < 8 ∧ rc.2 < 8 := by
  simp only [resolveCoopCoord] at h
  split at h
  · rename_i hc
    obtain ⟨hl, he⟩ := hc
    simp only [Except.ok.injEq] at h
    have hb := TensorProof.frag_bounds ⟨lane, hl⟩
    dsimp only at hb
    subst h
    exact ⟨hl, he, hb.1, by omega⟩
  · cases h

/-- Every successful verified NAX 16×16 resolution satisfies `lane < 32`, `elem < 8`, and lands in
`[0, 16) × [0, 16)`. -/
theorem resolveCoopCoord_nax_bounds {lane elem : Nat} {rc : Nat × Nat}
    (h : resolveCoopCoord (.nax_16x16 true) lane elem = .ok rc) :
    lane < 32 ∧ elem < 8 ∧ rc.1 < 16 ∧ rc.2 < 16 := by
  simp only [resolveCoopCoord, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
  split at h
  · rename_i hc
    obtain ⟨hl, he⟩ := hc
    simp only [Except.ok.injEq] at h
    have hb := TensorProof.fragNax_bounds ⟨lane, hl⟩
    dsimp only at hb
    subst h
    exact ⟨hl, he, by omega, by omega⟩
  · cases h

/-- **Apple9 8×8 cooperative coordinate injectivity**: distinct `(lane, elem)` pairs in
`[0, 32) × [0, 2)` map to distinct `(row, col)` matrix cells (bridging `TensorProof.frag_injective`). -/
theorem resolveCoopCoord_apple9_injective
    {lane₁ lane₂ elem₁ elem₂ : Nat} {rc : Nat × Nat}
    (h₁ : resolveCoopCoord .apple9_8x8 lane₁ elem₁ = .ok rc)
    (h₂ : resolveCoopCoord .apple9_8x8 lane₂ elem₂ = .ok rc) :
    lane₁ = lane₂ ∧ elem₁ = elem₂ := by
  obtain ⟨hl₁, he₁, _, _⟩ := resolveCoopCoord_apple9_bounds h₁
  obtain ⟨hl₂, he₂, _, _⟩ := resolveCoopCoord_apple9_bounds h₂
  simp only [resolveCoopCoord, hl₁, he₁, hl₂, he₂, and_self, ↓reduceIte, Except.ok.injEq] at h₁ h₂
  have heq : ((Tensor.frag lane₁).1, (Tensor.frag lane₁).2 + elem₁) =
             ((Tensor.frag lane₂).1, (Tensor.frag lane₂).2 + elem₂) := h₁.trans h₂.symm
  obtain ⟨hrow, hcol⟩ := Prod.mk.inj heq
  have hb₁ := TensorProof.frag_bounds ⟨lane₁, hl₁⟩
  have hb₂ := TensorProof.frag_bounds ⟨lane₂, hl₂⟩
  dsimp only at hb₁ hb₂
  have he : elem₁ = elem₂ := by omega
  have hfc : (Tensor.frag lane₁).2 = (Tensor.frag lane₂).2 := by omega
  have hfrag : Tensor.frag lane₁ = Tensor.frag lane₂ := Prod.ext hrow hfc
  have hlane : lane₁ = lane₂ :=
    congrArg Fin.val (TensorProof.frag_injective ⟨lane₁, hl₁⟩ ⟨lane₂, hl₂⟩ hfrag)
  exact ⟨hlane, he⟩

/-- **NAX 16×16 verified cooperative coordinate injectivity**: distinct `(lane, elem)` pairs in
`[0, 32) × [0, 8)` under `.nax_16x16 true` map to distinct `(row, col)` matrix cells (bridging
`TensorProof.fragNax_injective`). -/
theorem resolveCoopCoord_nax_injective
    {lane₁ lane₂ elem₁ elem₂ : Nat} {rc : Nat × Nat}
    (h₁ : resolveCoopCoord (.nax_16x16 true) lane₁ elem₁ = .ok rc)
    (h₂ : resolveCoopCoord (.nax_16x16 true) lane₂ elem₂ = .ok rc) :
    lane₁ = lane₂ ∧ elem₁ = elem₂ := by
  obtain ⟨hl₁, he₁, _, _⟩ := resolveCoopCoord_nax_bounds h₁
  obtain ⟨hl₂, he₂, _, _⟩ := resolveCoopCoord_nax_bounds h₂
  simp only [resolveCoopCoord, Bool.not_true, Bool.false_eq_true, hl₁, he₁, hl₂, he₂, and_self,
    ↓reduceIte, Except.ok.injEq] at h₁ h₂
  have heq : ((Tensor.fragNax lane₁).1 + (elem₁ / 4) * 8, (Tensor.fragNax lane₁).2 + elem₁ % 4) =
             ((Tensor.fragNax lane₂).1 + (elem₂ / 4) * 8, (Tensor.fragNax lane₂).2 + elem₂ % 4) :=
    h₁.trans h₂.symm
  obtain ⟨hrow, hcol⟩ := Prod.mk.inj heq
  have hb₁ := TensorProof.fragNax_bounds ⟨lane₁, hl₁⟩
  have hb₂ := TensorProof.fragNax_bounds ⟨lane₂, hl₂⟩
  dsimp only at hb₁ hb₂
  have hfr : (Tensor.fragNax lane₁).1 = (Tensor.fragNax lane₂).1 := by omega
  have hdiv : elem₁ / 4 = elem₂ / 4 := by omega
  have hmod : elem₁ % 4 = elem₂ % 4 := by omega
  have hfc : (Tensor.fragNax lane₁).2 = (Tensor.fragNax lane₂).2 := by omega
  have he : elem₁ = elem₂ := by omega
  have hfrag : Tensor.fragNax lane₁ = Tensor.fragNax lane₂ := Prod.ext hfr hfc
  have hlane : lane₁ = lane₂ :=
    congrArg Fin.val (TensorProof.fragNax_injective ⟨lane₁, hl₁⟩ ⟨lane₂, hl₂⟩ hfrag)
  exact ⟨hlane, he⟩

/-! ## Backing `TensorLayout` slices, symbolic tile loads, and symbolic `matmul2d` tiles -/

/-- 2D tensor index (innermost dimension first, matching `Tensor.index`) for logical `(row, col)`. -/
def tileIndex2d (row col : Nat) (trans : Bool) : List Nat :=
  if trans then [row, col] else [col, row]

/-- Decidable in-bounds check matching `TensorProof.InBounds`. -/
def inBoundsB : List Nat → List Nat → Bool
  | [], [] => true
  | i :: is, e :: es => decide (i < e) && inBoundsB is es
  | _, _ => false

theorem inBoundsB_iff : ∀ {idx ext : List Nat},
    inBoundsB idx ext = true ↔ TensorProof.InBounds idx ext
  | [], [] => by simp [inBoundsB, TensorProof.InBounds]
  | [], _ :: _ => by simp [inBoundsB, TensorProof.InBounds]
  | _ :: _, [] => by simp [inBoundsB, TensorProof.InBounds]
  | i :: is, e :: es => by
    simp only [inBoundsB, TensorProof.InBounds, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨fun ⟨h1, h2⟩ => ⟨h1, (inBoundsB_iff).mp h2⟩,
           fun ⟨h1, h2⟩ => ⟨h1, (inBoundsB_iff).mpr h2⟩⟩

/-- Backing memory descriptor for a 2D cooperative tile slice. -/
structure TileSlice where
  space : Nat := 1
  alloc : Nat := 0
  baseByte : Nat := 0
  layout : TensorProof.TensorLayout
  dt : Tensor.DT := .f32
  trans : Bool := false
  row0 : Nat := 0
  col0 : Nat := 0
  deriving Repr, Inhabited

/-- Load `n` consecutive little-endian input bytes starting at `l` into an `8 * n`-bit `Arg`. -/
def loadBytesLE (d : Dag) (l : Group.Loc) : Nat → Dag × Arg
  | 0 => (d, .imm 0)
  | 1 => d.inputByte l
  | n + 1 =>
    let (d, lo) := loadBytesLE d l n
    let (d, hi) := d.inputByte (l.add n)
    d.concat 8 (8 * (n + 1)) hi lo

/-- Promote a loaded tile element (`f16` / `bf16` / `f32`) to 32-bit binary32 via `Opq.mmaCvtF32`. -/
def promoteTileElemF32 (d : Dag) (dt : Tensor.DT) (raw : Arg) : Dag × Arg :=
  match dt with
  | .f32 => (d, raw)
  | .f16 => d.opaque (.mmaCvtF32 .half) raw
  | .bf16 => d.opaque (.mmaCvtF32 .bfloat) raw
  | _ => (d, raw)

/-- Emit a 64-bit unsigned bounds obligation `eoff < span` inside `d`. -/
def symTileBoundsObl (d : Dag) (eoff : Arg) (span : Nat) : Dag × Arg :=
  d.cmp .ult 64 eoff (.imm span)

/-- Result of loading a symbolic 2D tile from a backing `TileSlice`. -/
structure TileLoadResult where
  dag : Dag
  elems : Array (Array Arg)
  boundsObl : Arg
  deriving Inhabited

/-- Load a symbolic `rows × cols` tile from backing `TensorLayout` slice `s`, emitting backing
bounds obligations (`inBoundsB` and `TensorProof.elemOff < TensorProof.spanFrom 1`) for every
cell. -/
def symTileLoad (d : Dag) (s : TileSlice) (rows cols : Nat)
    (promoteF32 : Bool := true) : TileLoadResult :=
  let span := TensorProof.spanFrom 1 s.layout.ext s.layout.strides
  let init : Dag × Array (Array Arg) × Arg := (d, #[], .imm 1)
  let (dFinal, mat, oblFinal) := (List.range rows).foldl (fun (d, rowsAcc, obl) r =>
    let (d, rowElems, obl) := (List.range cols).foldl (fun (d, colAcc, obl) c =>
      let idx := tileIndex2d (s.row0 + r) (s.col0 + c) s.trans
      let eoff := TensorProof.elemOff idx s.layout.strides
      let (d, cellObl) :=
        if inBoundsB idx s.layout.ext then
          symTileBoundsObl d (.imm eoff) span
        else
          (d, .imm 0)
      let (d, obl) := d.and1 obl cellObl
      let boff := s.baseByte + TensorProof.elemByteOff s.dt eoff
      let loc : Group.Loc := { space := s.space, alloc := s.alloc, off := boff }
      let (d, raw) := loadBytesLE d loc s.dt.size
      let (d, val) := if promoteF32 then promoteTileElemF32 d s.dt raw else (d, raw)
      (d, colAcc.push val, obl)) (d, #[], obl)
    (d, rowsAcc.push rowElems, obl)) init
  { dag := dFinal, elems := mat, boundsObl := oblFinal }

/-- Result of lowering a symbolic `M × N × K` cooperative-tensor `matmul2d` tile. -/
structure MatmulTileResult where
  dag : Dag
  out : Array (Array Arg)
  boundsObl : Arg
  deriving Inhabited

/-- Core symbolic `M × N × K` matmul loop over `M × K` matrix `A`, `K × N` matrix `B`, and
optional `M × N` initial accumulator `C`, using `Opq.mmaFma32 ftz` (default) or `Opq.fma .float ftz`. -/
def symMatmul2dCore (d : Dag) (M N K : Nat)
    (A B : Array (Array Arg))
    (C : Option (Array (Array Arg)) := none)
    (ftz : Bool := true)
    (useMmaFma : Bool := true) : Dag × Array (Array Arg) :=
  let op : Opq := if useMmaFma then .mmaFma32 ftz else .fma .float ftz
  (List.range M).foldl (fun (d, outRows) i =>
    let (d, rowOut) := (List.range N).foldl (fun (d, rowAcc) j =>
      let acc0 : Arg := match C with
        | some cMat => (cMat.getD i #[]).getD j (.imm 0)
        | none => .imm 0
      let (d, acc) := (List.range K).foldl (fun (d, acc) k =>
        let a := (A.getD i #[]).getD k (.imm 0)
        let b := (B.getD k #[]).getD j (.imm 0)
        d.opaque op a b acc) (d, acc0)
      (d, rowAcc.push acc)) (d, #[])
    (d, outRows.push rowOut)) (d, #[])

/-- Symbolic cooperative-tensor `M × N × K` `matmul2d` tile: loads `A` (`M × K`), `B` (`K × N`),
and optional `C` (`M × N`) from backing `TensorLayout` slices, conjoins their backing bounds
obligations, and computes the symbolic `M × N` accumulator tile via `Opq.mmaFma32 ftz` (or
`Opq.fma .float ftz`). -/
def symMatmul2dTile (d : Dag) (M N K : Nat)
    (sliceA sliceB : TileSlice)
    (sliceC : Option TileSlice := none)
    (ftz : Bool := true)
    (useMmaFma : Bool := true) : MatmulTileResult :=
  let resA := symTileLoad d sliceA M K true
  let resB := symTileLoad resA.dag sliceB K N true
  let (d3, matC, oblC) := match sliceC with
    | some sc =>
      let resC := symTileLoad resB.dag sc M N true
      (resC.dag, some resC.elems, resC.boundsObl)
    | none => (resB.dag, none, .imm 1)
  let (d4, oblAB) := d3.and1 resA.boundsObl resB.boundsObl
  let (d5, boundsObl) := d4.and1 oblAB oblC
  let (d6, out) := symMatmul2dCore d5 M N K resA.elems resB.elems matC ftz useMmaFma
  { dag := d6, out, boundsObl }

/-- Cooperative-mode-gated `symMatmul2dTile`: fails closed on `.nax_16x16 false`. -/
def symMatmul2dTileCoop (mode : CoopMode) (d : Dag) (M N K : Nat)
    (sliceA sliceB : TileSlice)
    (sliceC : Option TileSlice := none)
    (ftz : Bool := true)
    (useMmaFma : Bool := true) : Except String MatmulTileResult :=
  match mode with
  | .nax_16x16 false => .error "unverified NAX cooperative layout"
  | _ => .ok (symMatmul2dTile d M N K sliceA sliceB sliceC ftz useMmaFma)

/-- Whether a `CoopMode` executes on NAX hardware (`Apple10+`). -/
def CoopMode.isNax : CoopMode → Bool
  | .apple9_8x8 => false
  | .nax_16x16 _ => true

/-- Hardware-profile bit-exactness gate for `matmul2d`: true iff `(lt, rt, dt)` is verified
bit-exact on the target hardware profile (`Sem.Tensor.exactTypesFor nax`).
On NAX (`nax = true`), `f16 × f16 → {f32, f16}` and `bf16 × bf16 → f32` use NAX accumulation and
return `false`; packed FP8/FP4 triples return `false` on every hardware profile. -/
def matmulExactOk (nax : Bool) (lt rt dt : Tensor.DT) : Bool :=
  (Tensor.exactTypesFor nax).contains (lt, rt, dt)

/-- Hardware-profile-checked `symMatmul2dTile`: **fails closed** with
`Except.error "non-bit-exact matmul2d types for hardware profile"` whenever
`(sliceA.dt, sliceB.dt, dstDt)` is not in `Sem.Tensor.exactTypesFor nax`, preventing NAX
`half`/`bf16` or FP8/FP4 tiles from ever being silently lowered to bit-exact sequential
`Opq.mmaFma32`. -/
def symMatmul2dTileChecked (nax : Bool) (d : Dag) (M N K : Nat)
    (sliceA sliceB : TileSlice)
    (sliceC : Option TileSlice := none)
    (dstDt : Tensor.DT := (sliceC.map (·.dt)).getD .f32)
    (ftz : Bool := true)
    (useMmaFma : Bool := true) : Except String MatmulTileResult :=
  if !matmulExactOk nax sliceA.dt sliceB.dt dstDt then
    .error "non-bit-exact matmul2d types for hardware profile"
  else
    .ok (symMatmul2dTile d M N K sliceA sliceB sliceC ftz useMmaFma)

/-- Cooperative-mode- and hardware-profile-checked `symMatmul2dTile`:
1. Fails closed on `.nax_16x16 false` (`"unverified NAX cooperative layout"`).
2. Enforces `matmulExactOk (nax || mode.isNax) sliceA.dt sliceB.dt dstDt` before lowering, failing
   closed with `"non-bit-exact matmul2d types for hardware profile"` on non-bit-exact type triples. -/
def symMatmul2dTileCoopChecked (mode : CoopMode) (d : Dag) (M N K : Nat)
    (sliceA sliceB : TileSlice)
    (sliceC : Option TileSlice := none)
    (dstDt : Tensor.DT := (sliceC.map (·.dt)).getD .f32)
    (nax : Bool := mode.isNax)
    (ftz : Bool := true)
    (useMmaFma : Bool := true) : Except String MatmulTileResult :=
  match mode with
  | .nax_16x16 false => .error "unverified NAX cooperative layout"
  | _ => symMatmul2dTileChecked (nax || mode.isNax) d M N K sliceA sliceB sliceC dstDt ftz useMmaFma

/-- **Fail-closed NAX `half` gate**: on NAX hardware (`nax = true`), `f16 × f16 → f32` and
`f16 × f16 → f16` tiles always fail closed in `symMatmul2dTileChecked`. -/
theorem symMatmul2dTileChecked_nax_half_err (d : Dag) (M N K : Nat)
    (sliceA sliceB : TileSlice) (sliceC : Option TileSlice)
    (dstDt : Tensor.DT) (ftz useMmaFma : Bool)
    (hA : sliceA.dt = .f16) (hB : sliceB.dt = .f16)
    (hD : dstDt = .f32 ∨ dstDt = .f16) :
    symMatmul2dTileChecked true d M N K sliceA sliceB sliceC dstDt ftz useMmaFma =
      .error "non-bit-exact matmul2d types for hardware profile" := by
  unfold symMatmul2dTileChecked
  rcases hD with rfl | rfl <;> rw [hA, hB] <;> rfl

/-- **Fail-closed NAX `bf16 → f32` gate**: on NAX hardware (`nax = true`), `bf16 × bf16 → f32`
always fails closed in `symMatmul2dTileChecked`. -/
theorem symMatmul2dTileChecked_nax_bf16_f32_err (d : Dag) (M N K : Nat)
    (sliceA sliceB : TileSlice) (sliceC : Option TileSlice)
    (ftz useMmaFma : Bool)
    (hA : sliceA.dt = .bf16) (hB : sliceB.dt = .bf16) :
    symMatmul2dTileChecked true d M N K sliceA sliceB sliceC .f32 ftz useMmaFma =
      .error "non-bit-exact matmul2d types for hardware profile" := by
  unfold symMatmul2dTileChecked
  rw [hA, hB]
  rfl

/-- **Fail-closed packed FP8/FP4 gate**: packed float left operands (`fp8e4m3`, `fp8e5m2`,
`fp4e2m1`) always fail closed in `symMatmul2dTileChecked` on every hardware profile (`nax : Bool`). -/
theorem symMatmul2dTileChecked_packed_err (nax : Bool) (d : Dag) (M N K : Nat)
    (sliceA sliceB : TileSlice) (sliceC : Option TileSlice)
    (dstDt : Tensor.DT) (ftz useMmaFma : Bool)
    (hPacked : sliceA.dt.isPackedFloat = true) :
    symMatmul2dTileChecked nax d M N K sliceA sliceB sliceC dstDt ftz useMmaFma =
      .error "non-bit-exact matmul2d types for hardware profile" := by
  have hFalse : matmulExactOk nax sliceA.dt sliceB.dt dstDt = false := by
    cases hdt : sliceA.dt <;> rw [hdt] at hPacked
    all_goals try exact absurd hPacked (by decide)
    all_goals cases nax <;> rfl
  simp [symMatmul2dTileChecked, hFalse]

/-- **General fail-closed gate**: any `(lt, rt, dt)` not in `exactTypesFor nax` returns `.error`. -/
theorem symMatmul2dTileChecked_err_of_not_exact (nax : Bool) (d : Dag) (M N K : Nat)
    (sliceA sliceB : TileSlice) (sliceC : Option TileSlice)
    (dstDt : Tensor.DT) (ftz useMmaFma : Bool)
    (hbad : matmulExactOk nax sliceA.dt sliceB.dt dstDt = false) :
    symMatmul2dTileChecked nax d M N K sliceA sliceB sliceC dstDt ftz useMmaFma =
      .error "non-bit-exact matmul2d types for hardware profile" := by
  simp [symMatmul2dTileChecked, hbad]

/-- **Exact-type pass-through**: whenever `(sliceA.dt, sliceB.dt, dstDt)` is in
`Sem.Tensor.exactTypesFor nax`, `symMatmul2dTileChecked` returns `.ok (symMatmul2dTile ...)`. -/
theorem symMatmul2dTileChecked_exact_ok (nax : Bool) (d : Dag) (M N K : Nat)
    (sliceA sliceB : TileSlice) (sliceC : Option TileSlice)
    (dstDt : Tensor.DT) (ftz useMmaFma : Bool)
    (hok : matmulExactOk nax sliceA.dt sliceB.dt dstDt = true) :
    symMatmul2dTileChecked nax d M N K sliceA sliceB sliceC dstDt ftz useMmaFma =
      .ok (symMatmul2dTile d M N K sliceA sliceB sliceC ftz useMmaFma) := by
  simp [symMatmul2dTileChecked, hok]

/-- Unverified NAX cooperative mode always fails closed in `symMatmul2dTileCoopChecked`. -/
theorem symMatmul2dTileCoopChecked_nax_unverified_err (d : Dag) (M N K : Nat)
    (sliceA sliceB : TileSlice) (sliceC : Option TileSlice)
    (dstDt : Tensor.DT) (nax ftz useMmaFma : Bool) :
    symMatmul2dTileCoopChecked (.nax_16x16 false) d M N K sliceA sliceB sliceC dstDt nax ftz useMmaFma =
      .error "unverified NAX cooperative layout" := rfl

/-- Verified cooperative mode with an exact type triple passes through `symMatmul2dTileCoopChecked`. -/
theorem symMatmul2dTileCoopChecked_exact_ok (mode : CoopMode) (d : Dag) (M N K : Nat)
    (sliceA sliceB : TileSlice) (sliceC : Option TileSlice)
    (dstDt : Tensor.DT) (nax ftz useMmaFma : Bool)
    (hmode : mode ≠ .nax_16x16 false)
    (hok : matmulExactOk (nax || mode.isNax) sliceA.dt sliceB.dt dstDt = true) :
    symMatmul2dTileCoopChecked mode d M N K sliceA sliceB sliceC dstDt nax ftz useMmaFma =
      .ok (symMatmul2dTile d M N K sliceA sliceB sliceC ftz useMmaFma) := by
  cases mode with
  | apple9_8x8 => exact symMatmul2dTileChecked_exact_ok _ d M N K sliceA sliceB sliceC dstDt ftz useMmaFma hok
  | nax_16x16 v =>
    cases v
    · exact absurd rfl hmode
    · exact symMatmul2dTileChecked_exact_ok _ d M N K sliceA sliceB sliceC dstDt ftz useMmaFma hok

/-- **Symbolic tile layout bounds bridge**: any positive-strided `TensorLayout` and in-bounds 2D
tile coordinate `(row, col)` has linear element offset strictly below the layout's backing span
(bridging `TensorProof.elemOff_lt_span`). -/
theorem tileLayout_elemOff_lt_span {L : TensorProof.TensorLayout}
    {row col : Nat} {trans : Bool}
    (hstr : TensorProof.PositiveStrided L.ext L.strides)
    (hb : TensorProof.InBounds (tileIndex2d row col trans) L.ext) :
    TensorProof.elemOff (tileIndex2d row col trans) L.strides <
      TensorProof.spanFrom 1 L.ext L.strides :=
  TensorProof.elemOff_lt_span hstr hb

private theorem tileIndex2d_add (r0 c0 r c : Nat) (trans : Bool) :
    TensorProof.addCoord (tileIndex2d r0 c0 trans) (tileIndex2d r c trans) =
      tileIndex2d (r0 + r) (c0 + c) trans := by
  cases trans <;> rfl

/-- Cooperative slice bounds safety: if a `TileSlice` covers an in-bounds `tileDim × tileDim` slice
of a `PositiveStrided` backing layout and `resolveCoopCoord mode lane elem = .ok (r, c)`, then
that lane's backing element offset lies strictly below `spanFrom 1`. -/
theorem tileSlice_coop_elemOff_lt_span {mode : CoopMode} {s : TileSlice}
    {lane elem : Nat} {rc : Nat × Nat}
    (hstr : TensorProof.PositiveStrided s.layout.ext s.layout.strides)
    (hslice : TensorProof.SliceInBounds
      (tileIndex2d s.row0 s.col0 s.trans)
      (tileIndex2d mode.tileDim mode.tileDim s.trans)
      s.layout.ext)
    (hres : resolveCoopCoord mode lane elem = .ok rc) :
    TensorProof.elemOff (tileIndex2d (s.row0 + rc.1) (s.col0 + rc.2) s.trans) s.layout.strides <
      TensorProof.spanFrom 1 s.layout.ext s.layout.strides := by
  have hlocal : TensorProof.InBounds (tileIndex2d rc.1 rc.2 s.trans)
      (tileIndex2d mode.tileDim mode.tileDim s.trans) := by
    cases mode with
    | apple9_8x8 =>
      obtain ⟨_, _, hr, hc⟩ := resolveCoopCoord_apple9_bounds hres
      cases s.trans <;> exact ⟨by assumption, by assumption, trivial⟩
    | nax_16x16 verified =>
      cases verified
      · rw [resolveCoopCoord_nax_unverified_err] at hres; cases hres
      · obtain ⟨_, _, hr, hc⟩ := resolveCoopCoord_nax_bounds hres
        cases s.trans <;> exact ⟨by assumption, by assumption, trivial⟩
  have hparent := TensorProof.slice_inBounds_parent hslice hlocal
  rw [tileIndex2d_add] at hparent
  exact tileLayout_elemOff_lt_span hstr hparent

/-- When a tile cell is in bounds of a `PositiveStrided` layout whose span fits in 64 bits,
its symbolic bounds obligation folds directly to `(d, .imm 1)` (which holds under every `V`). -/
theorem symTileBoundsObl_valid_of_inBounds (d : Dag) {L : TensorProof.TensorLayout}
    {row col : Nat} {trans : Bool}
    (hstr : TensorProof.PositiveStrided L.ext L.strides)
    (hb : TensorProof.InBounds (tileIndex2d row col trans) L.ext)
    (hspan64 : TensorProof.spanFrom 1 L.ext L.strides < 2 ^ 64) :
    symTileBoundsObl d
      (.imm (TensorProof.elemOff (tileIndex2d row col trans) L.strides))
      (TensorProof.spanFrom 1 L.ext L.strides) = (d, .imm 1) := by
  have hlt := tileLayout_elemOff_lt_span hstr hb
  have hoff64 : TensorProof.elemOff (tileIndex2d row col trans) L.strides < 2 ^ 64 :=
    Nat.lt_trans hlt hspan64
  unfold symTileBoundsObl Dag.cmp Dag.node
  simp only [allImm, immOf, Option.isSome_some, Bool.and_self, ↓reduceIte, Node.sem, Arg.val]
  have hult : (BitVec.ofNat 64 (TensorProof.elemOff (tileIndex2d row col trans) L.strides)).ult
      (BitVec.ofNat 64 (TensorProof.spanFrom 1 L.ext L.strides)) = true := by
    simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hoff64, Nat.mod_eq_of_lt hspan64,
      decide_eq_true_eq]
    exact hlt
  rw [hult]
  rfl

/-! ## Block-scaled FP4/FP8 packed-float decoding & scale-replica verification -/

/-- Decode OCP FP8 UE8M0 block scale byte to binary32 bits (via `Sem.PackedFloat.fp8UE8M0ToF32`). -/
@[inline] def decodeUE8M0 (b : UInt8) : UInt64 := PackedFloat.fp8UE8M0ToF32 b

/-- Decode 4-bit OCP FP4 E2M1 nibble to binary32 bits (via `Sem.PackedFloat.fp4E2M1ToF32`). -/
@[inline] def decodeFP4E2M1 (nib : UInt8) : UInt64 := PackedFloat.fp4E2M1ToF32 nib

/-- Decode OCP FP8 E4M3FN byte to binary32 bits (via `Sem.PackedFloat.fp8E4M3ToF32`). -/
@[inline] def decodeFP8E4M3 (b : UInt8) : UInt64 := PackedFloat.fp8E4M3ToF32 b

/-- Decode OCP FP8 E5M2 byte to binary32 bits (via `Sem.PackedFloat.fp8E5M2ToF32`). -/
@[inline] def decodeFP8E5M2 (b : UInt8) : UInt64 := PackedFloat.fp8E5M2ToF32 b

/-- Decode any `PackedFloat.PackedFmt` raw value to binary32 bits. -/
def decodePackedF32 (fmt : PackedFloat.PackedFmt) (raw : UInt8) : UInt64 :=
  match fmt with
  | .ue8m0 => decodeUE8M0 raw
  | .e2m1 => decodeFP4E2M1 raw
  | .e4m3 => decodeFP8E4M3 raw
  | .e5m2 => decodeFP8E5M2 raw

/-- Decode a block-scaled FP4/FP8 element `(elemRaw, scaleRaw)` with OCP UE8M0 scale into a
binary32 `Dag` operand using `Opq.fbin .mul .float ftz`. -/
def symDecodeBlockScaled (d : Dag) (fmt : PackedFloat.PackedFmt) (elemRaw scaleRaw : UInt8)
    (ftz : Bool := true) : Dag × Arg :=
  let elemBits := decodePackedF32 fmt elemRaw
  let scaleBits := decodeUE8M0 scaleRaw
  d.opaque (.fbin .mul .float ftz) (.imm elemBits.toNat) (.imm scaleBits.toNat)

/-- Every non-NaN UE8M0 block scale byte (`b < 255`) decodes to a non-NaN binary32 value. -/
theorem decodeUE8M0_nonnan (b : Fin 255) :
    Sem.Float.isNaN .float (decodeUE8M0 (UInt8.ofNat b.val)) = false :=
  PackedFloat.fp8UE8M0_nonnan b

/-- Helper fold for `scaleReplicaObls`: conjoins `r0 = r` (at width `w`) for every `r ∈ rs`
onto accumulator `acc`. -/
def scaleReplicaOblsAux (d : Dag) (r0 : Arg) (w : Nat) (acc : Arg) : List Arg → Dag × Arg
  | [] => (d, acc)
  | r :: rs =>
    let (d1, eqr) := d.eq w r0 r
    let (d2, acc1) := d1.and1 acc eqr
    scaleReplicaOblsAux d2 r0 w acc1 rs

/-- **Block-scaled FP4/FP8 scale-replica verification**: given a list of scale replica `Arg`s
(e.g., 4 lanes holding copies of a block's UE8M0 scale byte at width `w = 8`), emits the
conjunction of pairwise equality obligations `r₀ = r₁ ∧ r₀ = r₂ ∧ ... ∧ r₀ = rₖ`.
When all replicas are the same DAG `Arg`, every `Dag.eq` and `Dag.and1` folds immediately to
`(d, .imm 1)` without allocating any DAG nodes. -/
def scaleReplicaObls (d : Dag) (replicas : List Arg) (w : Nat) : Dag × Arg :=
  match replicas with
  | [] => (d, .imm 1)
  | r0 :: rest => scaleReplicaOblsAux d r0 w (.imm 1) rest

private theorem scaleReplicaOblsAux_same_dag (d : Dag) (x : Arg) (w : Nat) :
    ∀ rs : List Arg, (∀ r ∈ rs, r = x) →
      scaleReplicaOblsAux d x w (.imm 1) rs = (d, .imm 1)
  | [], _ => rfl
  | r :: rs, hall => by
    have hr : r = x := hall r (List.mem_cons_self ..)
    have hrs : ∀ r' ∈ rs, r' = x := fun r' hm => hall r' (List.mem_cons_of_mem _ hm)
    rw [hr]
    simp only [scaleReplicaOblsAux, Dag.eq, beq_self_eq_true, ↓reduceIte, Dag.and1]
    exact scaleReplicaOblsAux_same_dag d x w rs hrs

/-- **Fast-path identical-replica theorem**: when every replica in `replicas` is the exact same
DAG node `x`, `scaleReplicaObls` returns `(d, .imm 1)` with zero DAG allocations. -/
theorem scaleReplicaObls_same_dag (d : Dag) (x : Arg) (replicas : List Arg) (w : Nat)
    (hall : ∀ r ∈ replicas, r = x) :
    scaleReplicaObls d replicas w = (d, .imm 1) := by
  cases replicas with
  | nil => rfl
  | cons r0 rest =>
    have hr0 : r0 = x := hall r0 (List.mem_cons_self ..)
    have hrest : ∀ r ∈ rest, r = x := fun r hm => hall r (List.mem_cons_of_mem _ hm)
    rw [hr0]
    exact scaleReplicaOblsAux_same_dag d x w rest hrest

private theorem scaleReplicaOblsAux_spec (r0 : Arg) (w : Nat) :
    ∀ (rs : List Arg) (d : Dag) (acc : Arg) (d' : Dag) (obl : Arg),
      scaleReplicaOblsAux d r0 w acc rs = (d', obl) →
      d.Sub d' ∧ ∀ V m0 mf, d'.Cons V m0 mf →
        (holds V obl ↔ holds V acc ∧ ∀ r ∈ rs, r.val V w = r0.val V w)
  | [], d, acc, d', obl, h => by
    simp only [scaleReplicaOblsAux, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨Dag.Sub.refl _, fun _ _ _ _ => by simp⟩
  | r :: rs, d, acc, d', obl, h => by
    simp only [scaleReplicaOblsAux] at h
    rcases heq : d.eq w r0 r with ⟨d1, eqr⟩
    rw [heq] at h
    rcases hand : d1.and1 acc eqr with ⟨d2, acc1⟩
    rw [hand] at h
    obtain ⟨hs1, hv1⟩ := eq_val heq
    obtain ⟨hs2, hv2⟩ := and1_val hand
    obtain ⟨hs3, hv3⟩ := scaleReplicaOblsAux_spec r0 w rs d2 acc1 d' obl h
    refine ⟨hs1.trans (hs2.trans hs3), fun V m0 mf hc => ?_⟩
    rw [hv3 V m0 mf hc, hv2 V m0 mf (hc.mono hs3), hv1 V m0 mf ((hc.mono hs3).mono hs2)]
    simp only [List.forall_mem_cons]
    constructor
    · rintro ⟨⟨hacc, he⟩, hrest⟩
      exact ⟨hacc, he.symm, hrest⟩
    · rintro ⟨hacc, he, hrest⟩
      exact ⟨⟨hacc, he.symm⟩, hrest⟩

/-- Full biconditional specification of `scaleReplicaObls`: `d'` extends `d`, and under any
consistent valuation `V`, `holds V obl` iff every replica evaluates to the exact same `w`-bit
value as `replicas.head!`. -/
theorem scaleReplicaObls_spec {d d' : Dag} {replicas : List Arg} {w : Nat} {obl : Arg}
    (h : scaleReplicaObls d replicas w = (d', obl)) :
    d.Sub d' ∧ ∀ V m0 mf, d'.Cons V m0 mf →
      (holds V obl ↔ ∀ r ∈ replicas, r.val V w = (replicas.head!).val V w) := by
  cases replicas with
  | nil =>
    simp only [scaleReplicaObls, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨Dag.Sub.refl _, fun V _ _ _ => by simp [holds_imm]⟩
  | cons r0 rest =>
    simp only [scaleReplicaObls] at h
    obtain ⟨hsub, hiff⟩ := scaleReplicaOblsAux_spec r0 w rest d (.imm 1) d' obl h
    refine ⟨hsub, fun V m0 mf hc => ?_⟩
    rw [hiff V m0 mf hc]
    simp only [holds_imm, List.head!, List.forall_mem_cons, true_and]

/-- **Scale-replica verification soundness**: if `holds V obl` holds under a consistent valuation
`V` of `d'`, then every replica in `replicas` evaluates to the exact same `w`-bit value as
`replicas.head!`. -/
theorem scaleReplicaObls_sound {d d' : Dag} {replicas : List Arg} {w : Nat} {obl : Arg}
    (h : scaleReplicaObls d replicas w = (d', obl))
    {V : Nat → PBV} {m0 mf : Group.Loc → UInt8}
    (hc : d'.Cons V m0 mf) (hhold : holds V obl) :
    ∀ r ∈ replicas, r.val V w = (replicas.head!).val V w :=
  ((scaleReplicaObls_spec h).2 V m0 mf hc).mp hhold

end AIRLean.Prove.TensorBridge
