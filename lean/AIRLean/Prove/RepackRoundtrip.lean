/-! Quantized weight-repacking roundtrip & simdgroup-lane bijection verification (`RepackRoundtrip`). -/

namespace AIRLean.Prove.RepackRoundtrip

structure PackLayout where
  numLanes : Nat
  elemsPerLane : Nat
  valBound : Nat
  slotCount : Nat
  packElem : Nat → Nat → Nat → Nat
  unpackElem : Nat → Nat → Nat → Nat
  laneMap : Nat → Nat → Nat

structure RepackWitness where
  w : Nat
  laneId : Nat
  elemIdx : Nat
  packed : Nat
  unpacked : Nat
  deriving Repr, BEq, DecidableEq, Inhabited

structure LaneCollisionWitness where
  lane1 : Nat
  elem1 : Nat
  lane2 : Nat
  elem2 : Nat
  slot : Nat
  deriving Repr, BEq, DecidableEq, Inhabited

def findFirstNat {α : Type} (n : Nat) (f : Nat → Option α) : Option α := (List.range n).findSome? f

private theorem findFirstNat_eq_none_iff {α : Type} (n : Nat) (f : Nat → Option α) :
    findFirstNat n f = none ↔ ∀ k < n, f k = none := by
  simp only [findFirstNat, List.findSome?_eq_none_iff, List.mem_range]

private theorem findFirstNat_eq_some {α : Type} {n : Nat} {f : Nat → Option α} {x : α} (h : findFirstNat n f = some x) :
    ∃ k < n, f k = some x := by
  rw [findFirstNat, List.findSome?_eq_some_iff] at h; obtain ⟨_, k, _, hmem, hk, _⟩ := h
  exact ⟨k, List.mem_range.mp (by rw [hmem]; simp), hk⟩

def findRepackCounterexample (L : PackLayout) : Option RepackWitness :=
  findFirstNat L.numLanes fun laneId =>
    findFirstNat L.elemsPerLane fun elemIdx =>
      findFirstNat L.valBound fun w =>
        let packed := L.packElem w laneId elemIdx
        let unpacked := L.unpackElem packed laneId elemIdx
        if unpacked != w then some { w, laneId, elemIdx, packed, unpacked } else none

def checkRepackRoundtrip (L : PackLayout) : Bool := (findRepackCounterexample L).isNone

theorem checkRepackRoundtrip_sound (L : PackLayout) (hok : checkRepackRoundtrip L = true) :
    ∀ w < L.valBound, ∀ laneId < L.numLanes, ∀ elemIdx < L.elemsPerLane,
      L.unpackElem (L.packElem w laneId elemIdx) laneId elemIdx = w := by
  simp only [checkRepackRoundtrip, Option.isNone_iff_eq_none, findRepackCounterexample, findFirstNat_eq_none_iff] at hok
  intro w hw laneId hl elemIdx he
  have h3 := hok laneId hl elemIdx he w hw
  split at h3; · cases h3
  · rename_i hne; simpa [bne_iff_ne] using hne

theorem repack_counterexample_valid (L : PackLayout) (wit : RepackWitness) (h : findRepackCounterexample L = some wit) :
    wit.w < L.valBound ∧ wit.laneId < L.numLanes ∧ wit.elemIdx < L.elemsPerLane ∧
    wit.packed = L.packElem wit.w wit.laneId wit.elemIdx ∧
    wit.unpacked = L.unpackElem wit.packed wit.laneId wit.elemIdx ∧ wit.unpacked ≠ wit.w := by
  obtain ⟨laneId, hl, h1⟩ := findFirstNat_eq_some h
  obtain ⟨elemIdx, he, h2⟩ := findFirstNat_eq_some h1
  obtain ⟨w, hw, h3⟩ := findFirstNat_eq_some h2
  dsimp only at h3; split at h3
  · rename_i hne; simp only [Option.some.injEq] at h3; subst h3
    exact ⟨hw, hl, he, rfl, rfl, bne_iff_ne.mp hne⟩
  · cases h3

def findLaneCollision (L : PackLayout) : Option LaneCollisionWitness :=
  findFirstNat L.numLanes fun l1 =>
    findFirstNat L.elemsPerLane fun e1 =>
      findFirstNat L.numLanes fun l2 =>
        findFirstNat L.elemsPerLane fun e2 =>
          if (l1 != l2 || e1 != e2) && (L.laneMap l1 e1 == L.laneMap l2 e2) then
            some { lane1 := l1, elem1 := e1, lane2 := l2, elem2 := e2, slot := L.laneMap l1 e1 }
          else none

def checkLaneBounds (L : PackLayout) : Bool :=
  (findFirstNat L.numLanes fun l => findFirstNat L.elemsPerLane fun e =>
    if L.laneMap l e < L.slotCount then none else some (l, e)).isNone

def checkLaneBijection (L : PackLayout) : Bool :=
  (findLaneCollision L).isNone && checkLaneBounds L && (L.numLanes * L.elemsPerLane == L.slotCount)

theorem checkLaneBijection_injective (L : PackLayout) (hok : checkLaneBijection L = true) :
    ∀ l1 < L.numLanes, ∀ e1 < L.elemsPerLane, ∀ l2 < L.numLanes, ∀ e2 < L.elemsPerLane,
      L.laneMap l1 e1 = L.laneMap l2 e2 → l1 = l2 ∧ e1 = e2 := by
  simp only [checkLaneBijection, Bool.and_eq_true, Option.isNone_iff_eq_none, findLaneCollision, findFirstNat_eq_none_iff] at hok
  intro l1 hl1 e1 he1 l2 hl2 e2 he2 hmap
  have h4 := hok.1.1 l1 hl1 e1 he1 l2 hl2 e2 he2
  split at h4; · cases h4
  · rename_i hneg; simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, beq_iff_eq, hmap, and_true, not_or, ne_eq, Decidable.not_not] at hneg; exact hneg

theorem checkLaneBijection_inBounds (L : PackLayout) (hok : checkLaneBijection L = true) :
    ∀ l < L.numLanes, ∀ e < L.elemsPerLane, L.laneMap l e < L.slotCount := by
  simp only [checkLaneBijection, Bool.and_eq_true, checkLaneBounds, Option.isNone_iff_eq_none, findFirstNat_eq_none_iff] at hok
  intro l hl e he; have h2 := hok.1.2 l hl e he; split at h2; assumption; cases h2

theorem lane_collision_valid (L : PackLayout) (wit : LaneCollisionWitness) (h : findLaneCollision L = some wit) :
    wit.lane1 < L.numLanes ∧ wit.elem1 < L.elemsPerLane ∧ wit.lane2 < L.numLanes ∧ wit.elem2 < L.elemsPerLane ∧
    (wit.lane1 ≠ wit.lane2 ∨ wit.elem1 ≠ wit.elem2) ∧
    L.laneMap wit.lane1 wit.elem1 = wit.slot ∧ L.laneMap wit.lane2 wit.elem2 = wit.slot := by
  obtain ⟨l1, hl1, h1⟩ := findFirstNat_eq_some h; obtain ⟨e1, he1, h2⟩ := findFirstNat_eq_some h1
  obtain ⟨l2, hl2, h3⟩ := findFirstNat_eq_some h2; obtain ⟨e2, he2, h4⟩ := findFirstNat_eq_some h3
  split at h4
  · rename_i hc; simp only [Option.some.injEq] at h4; subst h4
    simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, beq_iff_eq] at hc
    exact ⟨hl1, he1, hl2, he2, hc.1, rfl, hc.2.symm⟩
  · cases h4

def validSimd4BitLayout : PackLayout :=
  { numLanes := 32, elemsPerLane := 2, valBound := 16, slotCount := 64
    packElem := fun w _ e => (w &&& 0xF) <<< ((e % 2) * 4)
    unpackElem := fun p _ e => (p >>> ((e % 2) * 4)) &&& 0xF
    laneMap := fun l e => l * 2 + e }

theorem validSimd4BitLayout_roundtrip : checkRepackRoundtrip validSimd4BitLayout = true := by decide
theorem validSimd4BitLayout_bijection : checkLaneBijection validSimd4BitLayout = true := by decide

end AIRLean.Prove.RepackRoundtrip
