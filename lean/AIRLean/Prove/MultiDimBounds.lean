/-!
# N-Dimensional Strided & Non-Wrap Bounds Certificate Checker (`Prove/MultiDimBounds.lean`)

Models arbitrary-rank N-dimensional GPU tensor indexing:
`base + ∑_{d=0}^{r-1} i_d * s_d + off`
with per-dimension extents `0 ≤ i_d < D_d` and stride bounds `0 ≤ s_d ≤ S_d`, discharging:
1. Universal OOB-freedom (`multiDimBounds_inRange`),
2. Universal 32-bit and 64-bit unsigned address non-wraparound (`multiDimBounds_noWrap32`,
   `multiDimBounds_noWrap64`),
3. Telescoping contiguity bound (`telescoping_contiguous_bound`): for row-major / contiguous
   strides `s_d = ∏_{k > d} D_k`, `∑ i_d * s_d < ∏ D_d`.

All definitions are total (zero `partial def`, zero `sorry`, standard 3 axioms only).
-/

namespace AIRLean.Prove.MultiDimBounds

/-- Specification of one tensor dimension: extent `dim` (`D_d`) and upper bound `strideBound` (`S_d`). -/
structure DimSpec where
  dim : Nat
  strideBound : Nat
  deriving Repr, BEq, DecidableEq, Inhabited

/-- N-dimensional strided memory access specification into a buffer of `bufBytes` bytes. -/
structure MultiDimAccess where
  base : Nat := 0
  dims : List DimSpec
  off : Nat := 0
  elemBytes : Nat
  bufBytes : Nat
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Inner product `∑_d coords[d] * strides[d]` over parallel coordinate and stride lists. -/
def dotProd : List Nat → List Nat → Nat
  | [], _ => 0
  | _, [] => 0
  | i :: is, s :: ss => i * s + dotProd is ss

/-- Product `∏_d dims[d]` of a list of dimension extents. -/
def listProd : List Nat → Nat
  | [] => 1
  | d :: ds => d * listProd ds

/-- Concrete byte offset `base + ∑_d coords[d] * strides[d] + off`. -/
def evalOffset (base : Nat) (coords strides : List Nat) (off : Nat) : Nat :=
  base + dotProd coords strides + off

/-- Coordinate validity predicate: `coords` matches `dims` rank and `0 ≤ i_d < D_d` for every `d`. -/
inductive ValidCoords : List DimSpec → List Nat → Prop where
  | nil : ValidCoords [] []
  | cons {ds : List DimSpec} {is : List Nat} {spec : DimSpec} {i : Nat} :
      i < spec.dim → ValidCoords ds is → ValidCoords (spec :: ds) (i :: is)

/-- Stride validity predicate: `strides` matches `dims` rank and `0 ≤ s_d ≤ S_d` for every `d`. -/
inductive ValidStrides : List DimSpec → List Nat → Prop where
  | nil : ValidStrides [] []
  | cons {ds : List DimSpec} {ss : List Nat} {spec : DimSpec} {s : Nat} :
      s ≤ spec.strideBound → ValidStrides ds ss → ValidStrides (spec :: ds) (s :: ss)

/-- Maximum possible dot-product sum `∑_d (D_d - 1) * S_d`. -/
def maxDotProd : List DimSpec → Nat
  | [] => 0
  | spec :: rest => (spec.dim - 1) * spec.strideBound + maxDotProd rest

/-- True iff any dimension has extent `0` (empty iteration domain — vacuously safe). -/
def hasEmptyDimB (dims : List DimSpec) : Bool :=
  dims.any (fun d => d.dim == 0)

/-- Maximum attainable byte offset across all valid coordinates and strides. -/
def maxOffset (acc : MultiDimAccess) : Nat :=
  acc.base + maxDotProd acc.dims + acc.off

/-- Decidable universal OOB-freedom checker for an N-dimensional strided access. -/
def checkMultiDimBoundsB (acc : MultiDimAccess) : Bool :=
  hasEmptyDimB acc.dims || decide (maxOffset acc + acc.elemBytes ≤ acc.bufBytes)

/-- Decidable universal 32-bit unsigned non-wraparound checker (`maxOffset + elemBytes < 2^32`). -/
def checkMultiDimNoWrap32B (acc : MultiDimAccess) : Bool :=
  hasEmptyDimB acc.dims || decide (maxOffset acc + acc.elemBytes < 2 ^ 32)

/-- Decidable universal 64-bit unsigned non-wraparound checker (`maxOffset + elemBytes < 2^64`). -/
def checkMultiDimNoWrap64B (acc : MultiDimAccess) : Bool :=
  hasEmptyDimB acc.dims || decide (maxOffset acc + acc.elemBytes < 2 ^ 64)

private theorem not_hasEmptyDim_of_validCoords {dims : List DimSpec} {coords : List Nat}
    (hc : ValidCoords dims coords) : hasEmptyDimB dims = false := by
  induction hc with
  | nil => rfl
  | @cons ds is spec i hlt _ ih =>
    unfold hasEmptyDimB at ih ⊢
    simp only [List.any_cons, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
    exact ⟨by omega, ih⟩

private theorem dotProd_le_maxDotProd {dims : List DimSpec} {coords strides : List Nat}
    (hc : ValidCoords dims coords) (hs : ValidStrides dims strides) :
    dotProd coords strides ≤ maxDotProd dims := by
  induction hc generalizing strides with
  | nil =>
    cases hs
    exact Nat.le_refl 0
  | @cons ds is spec i hlt _ ih =>
    cases hs with
    | cons hle hsRest =>
      simp only [dotProd, maxDotProd]
      have h1 : i ≤ spec.dim - 1 := by omega
      have hmul : i * _ ≤ (spec.dim - 1) * spec.strideBound := Nat.mul_le_mul h1 hle
      have hrest := ih hsRest
      omega

/-- **Theorem `multiDimBounds_inRange`**: if `checkMultiDimBoundsB acc = true`, then for EVERY
valid coordinate tuple `coords` (`0 ≤ i_d < D_d`) and EVERY bounded stride tuple `strides`
(`0 ≤ s_d ≤ S_d`), the access stays strictly within `[0, acc.bufBytes]`. -/
theorem multiDimBounds_inRange (acc : MultiDimAccess)
    (h : checkMultiDimBoundsB acc = true)
    (coords strides : List Nat)
    (hc : ValidCoords acc.dims coords) (hs : ValidStrides acc.dims strides) :
    evalOffset acc.base coords strides acc.off + acc.elemBytes ≤ acc.bufBytes := by
  unfold checkMultiDimBoundsB at h
  rw [not_hasEmptyDim_of_validCoords hc] at h
  simp only [Bool.false_or, decide_eq_true_eq] at h
  have hdp := dotProd_le_maxDotProd hc hs
  unfold evalOffset
  unfold maxOffset at h
  omega

/-- **Theorem `multiDimBounds_noWrap32`**: if `checkMultiDimNoWrap32B acc = true`, then for EVERY
valid `(coords, strides)` pair, the end byte offset strictly fits in unsigned 32-bit arithmetic
(`< 2^32`) and `BitVec.ofNat 32` suffers zero wraparound. -/
theorem multiDimBounds_noWrap32 (acc : MultiDimAccess)
    (h : checkMultiDimNoWrap32B acc = true)
    (coords strides : List Nat)
    (hc : ValidCoords acc.dims coords) (hs : ValidStrides acc.dims strides) :
    evalOffset acc.base coords strides acc.off + acc.elemBytes < 2 ^ 32 ∧
    (BitVec.ofNat 32 (evalOffset acc.base coords strides acc.off) +
      BitVec.ofNat 32 acc.elemBytes).toNat =
      evalOffset acc.base coords strides acc.off + acc.elemBytes := by
  unfold checkMultiDimNoWrap32B at h
  rw [not_hasEmptyDim_of_validCoords hc] at h
  simp only [Bool.false_or, decide_eq_true_eq] at h
  have hdp := dotProd_le_maxDotProd hc hs
  unfold evalOffset
  unfold maxOffset at h
  have hlt : acc.base + dotProd coords strides + acc.off + acc.elemBytes < 2 ^ 32 := by omega
  refine ⟨hlt, ?_⟩
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega : acc.base + dotProd coords strides + acc.off < 2 ^ 32)]
  rw [Nat.mod_eq_of_lt (by omega : acc.elemBytes < 2 ^ 32)]
  exact Nat.mod_eq_of_lt hlt

/-- **Theorem `multiDimBounds_noWrap64`**: 64-bit unsigned non-wraparound counterpart. -/
theorem multiDimBounds_noWrap64 (acc : MultiDimAccess)
    (h : checkMultiDimNoWrap64B acc = true)
    (coords strides : List Nat)
    (hc : ValidCoords acc.dims coords) (hs : ValidStrides acc.dims strides) :
    evalOffset acc.base coords strides acc.off + acc.elemBytes < 2 ^ 64 := by
  unfold checkMultiDimNoWrap64B at h
  rw [not_hasEmptyDim_of_validCoords hc] at h
  simp only [Bool.false_or, decide_eq_true_eq] at h
  have hdp := dotProd_le_maxDotProd hc hs
  unfold evalOffset
  unfold maxOffset at h
  omega

/-! ## Telescoping Contiguous (Row-Major) Strides -/

/-- Row-major contiguous stride predicate: `strides[d] = ∏_{k > d} dims[k]`. -/
inductive ContiguousStrides : List Nat → List Nat → Prop where
  | nil : ContiguousStrides [] []
  | cons {d : Nat} {ds ss : List Nat} :
      ContiguousStrides ds ss →
      ContiguousStrides (d :: ds) (listProd ds :: ss)

/-- Per-coordinate bounds `0 ≤ i_d < dims[d]` against a raw list of extents. -/
inductive CoordsInDims : List Nat → List Nat → Prop where
  | nil : CoordsInDims [] []
  | cons {d i : Nat} {ds is : List Nat} :
      i < d → CoordsInDims ds is → CoordsInDims (d :: ds) (i :: is)

/-- Decidable checker for row-major contiguous strides (`s_d = ∏_{k > d} dims[k]`). -/
def isContiguousStridesB : List Nat → List Nat → Bool
  | [], [] => true
  | _ :: ds, s :: ss => (s == listProd ds) && isContiguousStridesB ds ss
  | _, _ => false

theorem isContiguousStridesB_sound : ∀ dims strides,
    isContiguousStridesB dims strides = true → ContiguousStrides dims strides
  | [], [], _ => .nil
  | d :: ds, s :: ss, h => by
    simp only [isContiguousStridesB, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨rfl, hrest⟩
    exact .cons (isContiguousStridesB_sound ds ss hrest)
  | [], _ :: _, h => by simp [isContiguousStridesB] at h
  | _ :: _, [], h => by simp [isContiguousStridesB] at h

/-- **Theorem `telescoping_contiguous_bound`**: for ANY contiguous (row-major) N-dimensional
tensor with extents `dims` and strides `strides` (`s_d = ∏_{k > d} D_k`), and ANY valid coordinate
vector `coords` (`0 ≤ i_d < D_d`), the linearized offset satisfies the exact telescoping bound:
`∑_d i_d * s_d < ∏_d D_d`. -/
theorem telescoping_contiguous_bound {dims strides coords : List Nat}
    (hcontig : ContiguousStrides dims strides)
    (hcoords : CoordsInDims dims coords) :
    dotProd coords strides < listProd dims := by
  induction hcontig generalizing coords with
  | nil =>
    cases hcoords
    simp [dotProd, listProd]
  | @cons d ds ss hrest ih =>
    cases hcoords with
    | cons hi hcoordsRest =>
      rename_i i is
      have ihBound : dotProd is ss < listProd ds := ih hcoordsRest
      simp only [dotProd, listProd]
      have hi1 : i + 1 ≤ d := hi
      have hmul : (i + 1) * listProd ds ≤ d * listProd ds := Nat.mul_le_mul_right (listProd ds) hi1
      have hdist : (i + 1) * listProd ds = i * listProd ds + listProd ds := by
        rw [Nat.add_mul, Nat.one_mul]
      omega

end AIRLean.Prove.MultiDimBounds
