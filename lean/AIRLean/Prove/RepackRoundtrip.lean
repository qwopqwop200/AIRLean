/-!
# Multi-Variable Quantized Weight-Repacking Roundtrip & Simdgroup-Lane Invariance (`RepackRoundtrip`)

Quantized GEMM and Metal `simdgroup` / NAX kernels repack weights offline or in threadgroup memory
from logical `(w, laneId, elemIdx)` into hardware-interleaved nibbles/bytes and unpack them back
per SIMD lane during the dot product. Subtle bugs occur when:
1. `unpackElem (packElem w laneId elemIdx) laneId elemIdx ≠ w` for some weight code `w` or specific
   lane/element index (e.g., off-by-one nibble shift or wrong sign-extension mask); or
2. Two distinct `(lane1, elem1) ≠ (lane2, elem2)` map to the same linear output slot
   `laneMap lane1 elem1 = laneMap lane2 elem2` (silent overwrite / lane collision).

`RepackRoundtrip` provides total, decidable bounded verification and concrete counterexample
witness extraction with kernel-checked soundness theorems (zero `partial def`, zero `sorry`).

## Headline theorems
* `checkRepackRoundtrip_sound` — when `checkRepackRoundtrip L = true`, every
  `(w, laneId, elemIdx)` in `[0, valBound) × [0, numLanes) × [0, elemsPerLane)` round-trips
  exactly (`unpackElem (packElem w laneId elemIdx) laneId elemIdx = w`).
* `checkLaneBijection_injective` — when `checkLaneBijection L = true`, `laneMap` is injective on
  `[0, numLanes) × [0, elemsPerLane)` and maps strictly inside `[0, slotCount)`.
* `repack_counterexample_valid` — every `RepackWitness` returned by `findRepackCounterexample` is
  a genuine in-bounds counterexample where `unpacked ≠ w`.
* `lane_collision_valid` — every `LaneCollisionWitness` returned by `findLaneCollision` is a
  genuine pair of distinct in-bounds `(lane, elem)` coordinates colliding on the same slot.
-/

namespace AIRLean.Prove.RepackRoundtrip

/-- Specification of a quantized weight-repacking layout over `(w, laneId, elemIdx)`. -/
structure PackLayout where
  numLanes : Nat
  elemsPerLane : Nat
  valBound : Nat
  slotCount : Nat
  packElem : Nat → Nat → Nat → Nat
  unpackElem : Nat → Nat → Nat → Nat
  laneMap : Nat → Nat → Nat

/-- Concrete counterexample where `unpackElem (packElem w laneId elemIdx) laneId elemIdx ≠ w`. -/
structure RepackWitness where
  w : Nat
  laneId : Nat
  elemIdx : Nat
  packed : Nat
  unpacked : Nat
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Concrete collision witness where two distinct `(lane, elem)` pairs map to the same slot. -/
structure LaneCollisionWitness where
  lane1 : Nat
  elem1 : Nat
  lane2 : Nat
  elem2 : Nat
  slot : Nat
  deriving Repr, BEq, DecidableEq, Inhabited

/-! ## Bounded structural search helpers (total, no `partial def`) -/

/-- Find the first `k < n` where `f k = some x`, searching `0, 1, ..., n - 1`. -/
def findFirstNat {α : Type} (n : Nat) (f : Nat → Option α) : Option α :=
  (List.range n).findSome? f

private theorem findFirstNat_eq_none_iff {α : Type} (n : Nat) (f : Nat → Option α) :
    findFirstNat n f = none ↔ ∀ k < n, f k = none := by
  unfold findFirstNat
  rw [List.findSome?_eq_none_iff]
  constructor
  · intro h k hk
    exact h k (List.mem_range.mpr hk)
  · intro h k hk
    exact h k (List.mem_range.mp hk)

private theorem findFirstNat_eq_some {α : Type} {n : Nat} {f : Nat → Option α} {x : α}
    (h : findFirstNat n f = some x) :
    ∃ k < n, f k = some x := by
  unfold findFirstNat at h
  rw [List.findSome?_eq_some_iff] at h
  obtain ⟨_, k, _, hmem, hk, _⟩ := h
  have hkr : k ∈ List.range n := by
    rw [hmem]; simp
  exact ⟨k, List.mem_range.mp hkr, hk⟩

/-! ## Roundtrip verification and counterexample extraction -/

/-- Search all `(laneId, elemIdx, w)` in `[0, numLanes) × [0, elemsPerLane) × [0, valBound)` for
the first roundtrip failure `unpackElem (packElem w laneId elemIdx) laneId elemIdx ≠ w`. -/
def findRepackCounterexample (L : PackLayout) : Option RepackWitness :=
  findFirstNat L.numLanes fun laneId =>
    findFirstNat L.elemsPerLane fun elemIdx =>
      findFirstNat L.valBound fun w =>
        let packed := L.packElem w laneId elemIdx
        let unpacked := L.unpackElem packed laneId elemIdx
        if unpacked != w then
          some { w, laneId, elemIdx, packed, unpacked }
        else
          none

/-- Decidable bounded roundtrip verifier: `true` iff no counterexample exists. -/
def checkRepackRoundtrip (L : PackLayout) : Bool :=
  (findRepackCounterexample L).isNone

/-- **Soundness of `checkRepackRoundtrip`**: returning `true` guarantees exact roundtrip for every
in-bounds `(w, laneId, elemIdx)`. -/
theorem checkRepackRoundtrip_sound (L : PackLayout)
    (hok : checkRepackRoundtrip L = true) :
    ∀ w < L.valBound, ∀ laneId < L.numLanes, ∀ elemIdx < L.elemsPerLane,
      L.unpackElem (L.packElem w laneId elemIdx) laneId elemIdx = w := by
  unfold checkRepackRoundtrip at hok
  rw [Option.isNone_iff_eq_none] at hok
  unfold findRepackCounterexample at hok
  rw [findFirstNat_eq_none_iff] at hok
  intro w hw laneId hl elemIdx he
  have h1 := hok laneId hl
  rw [findFirstNat_eq_none_iff] at h1
  have h2 := h1 elemIdx he
  rw [findFirstNat_eq_none_iff] at h2
  have h3 := h2 w hw
  dsimp only at h3
  split at h3
  · cases h3
  · rename_i hne
    simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hne
    exact hne

/-- **Validity of `findRepackCounterexample`**: every emitted `RepackWitness` is strictly in-bounds
and witnesses `unpackElem (packElem w laneId elemIdx) laneId elemIdx ≠ w`. -/
theorem repack_counterexample_valid (L : PackLayout) (wit : RepackWitness)
    (h : findRepackCounterexample L = some wit) :
    wit.w < L.valBound ∧ wit.laneId < L.numLanes ∧ wit.elemIdx < L.elemsPerLane ∧
    wit.packed = L.packElem wit.w wit.laneId wit.elemIdx ∧
    wit.unpacked = L.unpackElem wit.packed wit.laneId wit.elemIdx ∧
    wit.unpacked ≠ wit.w := by
  unfold findRepackCounterexample at h
  obtain ⟨laneId, hl, h1⟩ := findFirstNat_eq_some h
  obtain ⟨elemIdx, he, h2⟩ := findFirstNat_eq_some h1
  obtain ⟨w, hw, h3⟩ := findFirstNat_eq_some h2
  dsimp only at h3
  split at h3
  · rename_i hne
    simp only [Option.some.injEq] at h3
    subst h3
    simp only [bne_iff_ne] at hne
    exact ⟨hw, hl, he, rfl, rfl, hne⟩
  · cases h3

/-! ## Simdgroup lane-map injectivity & bijection verification -/

/-- Search for two distinct `(lane1, elem1) ≠ (lane2, elem2)` in
`[0, numLanes) × [0, elemsPerLane)` that collide on the same linear slot `laneMap`. -/
def findLaneCollision (L : PackLayout) : Option LaneCollisionWitness :=
  findFirstNat L.numLanes fun l1 =>
    findFirstNat L.elemsPerLane fun e1 =>
      findFirstNat L.numLanes fun l2 =>
        findFirstNat L.elemsPerLane fun e2 =>
          if (l1 != l2 || e1 != e2) && (L.laneMap l1 e1 == L.laneMap l2 e2) then
            some { lane1 := l1, elem1 := e1, lane2 := l2, elem2 := e2, slot := L.laneMap l1 e1 }
          else
            none

/-- Check that every in-bounds `(lane, elem)` maps strictly inside `[0, L.slotCount)`. -/
def checkLaneBounds (L : PackLayout) : Bool :=
  (findFirstNat L.numLanes fun l =>
    findFirstNat L.elemsPerLane fun e =>
      if L.laneMap l e < L.slotCount then none else some (l, e)).isNone

/-- Decidable lane bijection checker: no collisions, all slots in bounds, and cardinalities match
(`numLanes * elemsPerLane == slotCount`). -/
def checkLaneBijection (L : PackLayout) : Bool :=
  (findLaneCollision L).isNone &&
  checkLaneBounds L &&
  (L.numLanes * L.elemsPerLane == L.slotCount)

/-- **Injectivity soundness of `checkLaneBijection`**: if `checkLaneBijection L = true`, then
distinct `(lane, elem)` coordinates always map to distinct linear output slots. -/
theorem checkLaneBijection_injective (L : PackLayout)
    (hok : checkLaneBijection L = true) :
    ∀ l1 < L.numLanes, ∀ e1 < L.elemsPerLane,
    ∀ l2 < L.numLanes, ∀ e2 < L.elemsPerLane,
      L.laneMap l1 e1 = L.laneMap l2 e2 → l1 = l2 ∧ e1 = e2 := by
  simp only [checkLaneBijection, Bool.and_eq_true, Option.isNone_iff_eq_none] at hok
  have hcol := hok.1.1
  unfold findLaneCollision at hcol
  rw [findFirstNat_eq_none_iff] at hcol
  intro l1 hl1 e1 he1 l2 hl2 e2 he2 hmap
  have h1 := hcol l1 hl1
  rw [findFirstNat_eq_none_iff] at h1
  have h2 := h1 e1 he1
  rw [findFirstNat_eq_none_iff] at h2
  have h3 := h2 l2 hl2
  rw [findFirstNat_eq_none_iff] at h3
  have h4 := h3 e2 he2
  split at h4
  · cases h4
  · rename_i hneg
    simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, beq_iff_eq, hmap, and_true,
      not_or, ne_eq, Decidable.not_not] at hneg
    exact hneg

/-- Every in-bounds `(lane, elem)` lands strictly below `L.slotCount` when `checkLaneBijection`
passes. -/
theorem checkLaneBijection_inBounds (L : PackLayout)
    (hok : checkLaneBijection L = true) :
    ∀ l < L.numLanes, ∀ e < L.elemsPerLane, L.laneMap l e < L.slotCount := by
  simp only [checkLaneBijection, Bool.and_eq_true, checkLaneBounds, Option.isNone_iff_eq_none] at hok
  have hb := hok.1.2
  rw [findFirstNat_eq_none_iff] at hb
  intro l hl e he
  have h1 := hb l hl
  rw [findFirstNat_eq_none_iff] at h1
  have h2 := h1 e he
  split at h2
  · assumption
  · cases h2

/-- **Validity of `findLaneCollision`**: every returned `LaneCollisionWitness` is a genuine pair
of distinct in-bounds `(lane, elem)` coordinates mapping to the same slot. -/
theorem lane_collision_valid (L : PackLayout) (wit : LaneCollisionWitness)
    (h : findLaneCollision L = some wit) :
    wit.lane1 < L.numLanes ∧ wit.elem1 < L.elemsPerLane ∧
    wit.lane2 < L.numLanes ∧ wit.elem2 < L.elemsPerLane ∧
    (wit.lane1 ≠ wit.lane2 ∨ wit.elem1 ≠ wit.elem2) ∧
    L.laneMap wit.lane1 wit.elem1 = wit.slot ∧
    L.laneMap wit.lane2 wit.elem2 = wit.slot := by
  unfold findLaneCollision at h
  obtain ⟨l1, hl1, h1⟩ := findFirstNat_eq_some h
  obtain ⟨e1, he1, h2⟩ := findFirstNat_eq_some h1
  obtain ⟨l2, hl2, h3⟩ := findFirstNat_eq_some h2
  obtain ⟨e2, he2, h4⟩ := findFirstNat_eq_some h3
  split at h4
  · rename_i hc
    simp only [Option.some.injEq] at h4
    subst h4
    simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, beq_iff_eq] at hc
    exact ⟨hl1, he1, hl2, he2, hc.1, rfl, hc.2.symm⟩
  · cases h4

/-! ## Reference Metal 32-lane SIMD 4-bit weight-repack layouts (valid vs buggy examples) -/

/-- Valid 32-lane × 2-element 4-bit nibble-interleaved weight repacking layout:
even element occupies low nibble (`shift 0`), odd element occupies high nibble (`shift 4`),
and lane `l` owns slots `2 * l` and `2 * l + 1` (bijective onto `[0, 64)`). -/
def validSimd4BitLayout : PackLayout :=
  { numLanes := 32
    elemsPerLane := 2
    valBound := 16
    slotCount := 64
    packElem := fun w _ e => (w &&& 0xF) <<< ((e % 2) * 4)
    unpackElem := fun p _ e => (p >>> ((e % 2) * 4)) &&& 0xF
    laneMap := fun l e => l * 2 + e }

/-- Buggy 4-bit weight repacking layout where `unpackElem` uses a 3-bit mask (`0x7`) instead of
`0xF`, silently dropping the MSB of every weight `w ≥ 8`. -/
def buggyMaskSimd4BitLayout : PackLayout :=
  { validSimd4BitLayout with
    unpackElem := fun p _ e => (p >>> ((e % 2) * 4)) &&& 0x7 }

/-- Buggy lane mapping where adjacent lanes collide on `l / 2 * 2 + e`. -/
def collidingSimd4BitLayout : PackLayout :=
  { validSimd4BitLayout with
    laneMap := fun l e => (l / 2) * 2 + e }

theorem validSimd4BitLayout_roundtrip : checkRepackRoundtrip validSimd4BitLayout = true := by
  decide

theorem validSimd4BitLayout_bijection : checkLaneBijection validSimd4BitLayout = true := by
  decide

end AIRLean.Prove.RepackRoundtrip
