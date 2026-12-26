/-! N-dimensional strided & non-wrap bounds certificate checker (`MultiDimBounds`). -/

namespace AIRLean.Prove.MultiDimBounds

structure DimSpec where
  dim : Nat
  strideBound : Nat
  deriving Repr, BEq, DecidableEq, Inhabited

structure MultiDimAccess where
  base : Nat := 0
  dims : List DimSpec
  off : Nat := 0
  elemBytes : Nat
  bufBytes : Nat
  deriving Repr, BEq, DecidableEq, Inhabited

def dotProd : List Nat → List Nat → Nat
  | [], _ | _, [] => 0
  | i :: is, s :: ss => i * s + dotProd is ss

def listProd : List Nat → Nat
  | [] => 1
  | d :: ds => d * listProd ds

def evalOffset (base : Nat) (coords strides : List Nat) (off : Nat) : Nat := base + dotProd coords strides + off

inductive ValidCoords : List DimSpec → List Nat → Prop where
  | nil : ValidCoords [] []
  | cons {ds : List DimSpec} {is : List Nat} {spec : DimSpec} {i : Nat} :
      i < spec.dim → ValidCoords ds is → ValidCoords (spec :: ds) (i :: is)

inductive ValidStrides : List DimSpec → List Nat → Prop where
  | nil : ValidStrides [] []
  | cons {ds : List DimSpec} {ss : List Nat} {spec : DimSpec} {s : Nat} :
      s ≤ spec.strideBound → ValidStrides ds ss → ValidStrides (spec :: ds) (s :: ss)

def maxDotProd : List DimSpec → Nat
  | [] => 0
  | spec :: rest => (spec.dim - 1) * spec.strideBound + maxDotProd rest

def hasEmptyDimB (dims : List DimSpec) : Bool := dims.any (·.dim == 0)
def maxOffset (acc : MultiDimAccess) : Nat := acc.base + maxDotProd acc.dims + acc.off
def checkMultiDimBoundsB (acc : MultiDimAccess) : Bool := hasEmptyDimB acc.dims || decide (maxOffset acc + acc.elemBytes ≤ acc.bufBytes)
def checkMultiDimNoWrap32B (acc : MultiDimAccess) : Bool := hasEmptyDimB acc.dims || decide (maxOffset acc + acc.elemBytes < 2 ^ 32)
def checkMultiDimNoWrap64B (acc : MultiDimAccess) : Bool := hasEmptyDimB acc.dims || decide (maxOffset acc + acc.elemBytes < 2 ^ 64)

private theorem not_hasEmptyDim_of_validCoords {dims : List DimSpec} {coords : List Nat} (hc : ValidCoords dims coords) :
    hasEmptyDimB dims = false := by
  induction hc with
  | nil => rfl
  | @cons _ _ _ _ hlt _ ih =>
    unfold hasEmptyDimB at ih ⊢; simp only [List.any_cons, Bool.or_eq_false_iff, beq_eq_false_iff_ne]; exact ⟨by omega, ih⟩

private theorem dotProd_le_maxDotProd {dims : List DimSpec} {coords strides : List Nat}
    (hc : ValidCoords dims coords) (hs : ValidStrides dims strides) : dotProd coords strides ≤ maxDotProd dims := by
  induction hc generalizing strides with
  | nil => cases hs; exact Nat.le_refl 0
  | @cons _ _ spec i hlt _ ih =>
    cases hs with
    | cons hle hsRest =>
      simp only [dotProd, maxDotProd]
      have := Nat.mul_le_mul (show i ≤ spec.dim - 1 by omega) hle; have := ih hsRest; omega

private theorem evalOffset_le_maxOffset {acc : MultiDimAccess} {coords strides : List Nat}
    (hc : ValidCoords acc.dims coords) (hs : ValidStrides acc.dims strides) :
    evalOffset acc.base coords strides acc.off ≤ maxOffset acc := by
  have := dotProd_le_maxDotProd hc hs; unfold evalOffset maxOffset; omega

theorem multiDimBounds_inRange (acc : MultiDimAccess) (h : checkMultiDimBoundsB acc = true)
    (coords strides : List Nat) (hc : ValidCoords acc.dims coords) (hs : ValidStrides acc.dims strides) :
    evalOffset acc.base coords strides acc.off + acc.elemBytes ≤ acc.bufBytes := by
  simp only [checkMultiDimBoundsB, not_hasEmptyDim_of_validCoords hc, Bool.false_or, decide_eq_true_eq] at h
  have := evalOffset_le_maxOffset hc hs; omega

theorem multiDimBounds_noWrap32 (acc : MultiDimAccess) (h : checkMultiDimNoWrap32B acc = true)
    (coords strides : List Nat) (hc : ValidCoords acc.dims coords) (hs : ValidStrides acc.dims strides) :
    evalOffset acc.base coords strides acc.off + acc.elemBytes < 2 ^ 32 ∧
    (BitVec.ofNat 32 (evalOffset acc.base coords strides acc.off) + BitVec.ofNat 32 acc.elemBytes).toNat =
      evalOffset acc.base coords strides acc.off + acc.elemBytes := by
  simp only [checkMultiDimNoWrap32B, not_hasEmptyDim_of_validCoords hc, Bool.false_or, decide_eq_true_eq] at h
  have := evalOffset_le_maxOffset hc hs
  have hlt : evalOffset acc.base coords strides acc.off + acc.elemBytes < 2 ^ 32 := by omega
  refine ⟨hlt, ?_⟩
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega : evalOffset acc.base coords strides acc.off < 2 ^ 32),
    Nat.mod_eq_of_lt (by omega : acc.elemBytes < 2 ^ 32), Nat.mod_eq_of_lt hlt]

theorem multiDimBounds_noWrap64 (acc : MultiDimAccess) (h : checkMultiDimNoWrap64B acc = true)
    (coords strides : List Nat) (hc : ValidCoords acc.dims coords) (hs : ValidStrides acc.dims strides) :
    evalOffset acc.base coords strides acc.off + acc.elemBytes < 2 ^ 64 := by
  simp only [checkMultiDimNoWrap64B, not_hasEmptyDim_of_validCoords hc, Bool.false_or, decide_eq_true_eq] at h
  have := evalOffset_le_maxOffset hc hs; omega

inductive ContiguousStrides : List Nat → List Nat → Prop where
  | nil : ContiguousStrides [] []
  | cons {d : Nat} {ds ss : List Nat} : ContiguousStrides ds ss → ContiguousStrides (d :: ds) (listProd ds :: ss)

inductive CoordsInDims : List Nat → List Nat → Prop where
  | nil : CoordsInDims [] []
  | cons {d i : Nat} {ds is : List Nat} : i < d → CoordsInDims ds is → CoordsInDims (d :: ds) (i :: is)

def isContiguousStridesB : List Nat → List Nat → Bool
  | [], [] => true
  | _ :: ds, s :: ss => (s == listProd ds) && isContiguousStridesB ds ss
  | _, _ => false

theorem isContiguousStridesB_sound : ∀ dims strides, isContiguousStridesB dims strides = true → ContiguousStrides dims strides
  | [], [], _ => .nil
  | _ :: ds, _ :: ss, h => by simp only [isContiguousStridesB, Bool.and_eq_true, beq_iff_eq] at h; exact h.1 ▸ .cons (isContiguousStridesB_sound ds ss h.2)
  | [], _ :: _, h | _ :: _, [], h => by simp [isContiguousStridesB] at h

theorem telescoping_contiguous_bound {dims strides coords : List Nat}
    (hcontig : ContiguousStrides dims strides) (hcoords : CoordsInDims dims coords) : dotProd coords strides < listProd dims := by
  induction hcontig generalizing coords with
  | nil => cases hcoords; simp [dotProd, listProd]
  | @cons d ds ss _ ih =>
    cases hcoords with
    | cons hi hcoordsRest =>
      rename_i i is
      have := ih hcoordsRest; simp only [dotProd, listProd]
      have hmul : (i + 1) * listProd ds ≤ d * listProd ds := Nat.mul_le_mul_right (listProd ds) hi
      rw [Nat.add_mul, Nat.one_mul] at hmul; omega

end AIRLean.Prove.MultiDimBounds
