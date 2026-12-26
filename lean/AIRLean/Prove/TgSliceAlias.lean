import Lean.Data.Json

/-! Unified dynamic threadgroup window & intra-allocation slice-alias prover (`TgSliceAlias`). -/

namespace AIRLean.Prove.TgSliceAlias

open Lean (Json)

inductive SliceAccess where | readOnly | writeOnly | readWrite deriving Repr, DecidableEq, Inhabited

structure TgSlice where
  name   : String
  base   : Nat
  size   : Nat
  align  : Nat := 1
  epoch  : Nat := 0
  access : SliceAccess := .readWrite
  deriving Repr, DecidableEq, Inhabited

structure TgWindow where
  tgLen  : Nat
  slices : List TgSlice
  deriving Repr, DecidableEq, Inhabited

def TgSlice.isWriter (s : TgSlice) : Bool := s.access != .readOnly
def TgSlice.containsByte (s : TgSlice) (off : Nat) : Prop := s.base ≤ off ∧ off < s.base + s.size
def TgSlice.inBoundsB (tgLen : Nat) (s : TgSlice) : Bool := decide (s.base + s.size ≤ tgLen)
def TgSlice.alignedB (s : TgSlice) : Bool := decide (0 < s.align ∧ s.base % s.align = 0)

def slicesOverlapB (a b : TgSlice) : Bool :=
  (a.epoch == b.epoch) && (a.isWriter || b.isWriter) &&
  decide (0 < a.size ∧ 0 < b.size ∧ a.base < b.base + b.size ∧ b.base < a.base + a.size)

structure TgOverlapWitness where
  sliceA      : String
  sliceB      : String
  witnessByte : Nat
  epoch       : Nat
  deriving Repr, DecidableEq, Inhabited

def findOverlapWith (a : TgSlice) : List TgSlice → Option TgOverlapWitness
  | [] => none
  | b :: rest =>
    if slicesOverlapB a b then some { sliceA := a.name, sliceB := b.name, witnessByte := Nat.max a.base b.base, epoch := a.epoch }
    else findOverlapWith a rest

def findOverlapInList : List TgSlice → Option TgOverlapWitness
  | [] => none
  | a :: rest => findOverlapWith a rest |>.orElse fun _ => findOverlapInList rest

def findTgSliceOverlap (w : TgWindow) : Option TgOverlapWitness := findOverlapInList w.slices

def allPairsDisjointB : List TgSlice → Bool
  | [] => true
  | a :: rest => rest.all (fun b => !slicesOverlapB a b) && allPairsDisjointB rest

def checkTgWindowB (w : TgWindow) : Bool :=
  w.slices.all (fun s => s.inBoundsB w.tgLen && s.alignedB) && allPairsDisjointB w.slices

private theorem slicesOverlapB_symm (a b : TgSlice) : slicesOverlapB a b = slicesOverlapB b a := by
  apply Bool.eq_iff_iff.mpr; unfold slicesOverlapB
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, decide_eq_true_eq]
  constructor <;> rintro ⟨⟨heq, hwr⟩, h1, h2, h3, h4⟩ <;> exact ⟨⟨heq.symm, hwr.symm⟩, h2, h1, h4, h3⟩

private theorem allPairsDisjointB_indexed :
    ∀ (xs : List TgSlice), allPairsDisjointB xs = true →
      ∀ (i j : Nat) (hi : i < xs.length) (hj : j < xs.length), i < j → slicesOverlapB (xs[i]'hi) (xs[j]'hj) = false
  | [], _, _, _, hi, _, _ => absurd hi (Nat.not_lt_zero _)
  | _ :: rest, h, i, j, hi, hj, hlt => by
    simp only [allPairsDisjointB, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at h
    cases i with
    | zero => cases j with
      | zero => omega
      | succ j' => exact h.1 (rest[j']'(by simp at hj; omega)) (List.getElem_mem _)
    | succ i' => cases j with
      | zero => omega
      | succ j' => exact allPairsDisjointB_indexed rest h.2 i' j' (by simp at hi; omega) (by simp at hj; omega) (by omega)

theorem tgSlices_disjoint_no_alias (w : TgWindow) (h : checkTgWindowB w = true) :
    (∀ s ∈ w.slices, s.base + s.size ≤ w.tgLen ∧ 0 < s.align ∧ s.align ∣ s.base) ∧
    (∀ (i j : Nat) (hi : i < w.slices.length) (hj : j < w.slices.length), i ≠ j →
      (w.slices[i]'hi).epoch = (w.slices[j]'hj).epoch →
      ((w.slices[i]'hi).isWriter = true ∨ (w.slices[j]'hj).isWriter = true) →
      ∀ off : Nat, ¬ ((w.slices[i]'hi).containsByte off ∧ (w.slices[j]'hj).containsByte off)) := by
  simp only [checkTgWindowB, Bool.and_eq_true, List.all_eq_true] at h
  refine ⟨fun s hs => ?_, fun i j hi hj hne hepoch hwr off ⟨hc1, hc2⟩ => ?_⟩
  · have hm := h.1 s hs; simp only [Bool.and_eq_true, TgSlice.inBoundsB, TgSlice.alignedB, decide_eq_true_eq] at hm
    exact ⟨hm.1, hm.2.1, Nat.dvd_of_mod_eq_zero hm.2.2⟩
  · have hnoOv : slicesOverlapB (w.slices[i]'hi) (w.slices[j]'hj) = false := by
      rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
      · exact allPairsDisjointB_indexed w.slices h.2 i j hi hj hlt
      · rw [slicesOverlapB_symm]; exact allPairsDisjointB_indexed w.slices h.2 j i hj hi hgt
    unfold TgSlice.containsByte at hc1 hc2
    have hov : slicesOverlapB (w.slices[i]'hi) (w.slices[j]'hj) = true := by
      simp only [slicesOverlapB, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, decide_eq_true_eq]
      exact ⟨⟨hepoch, hwr⟩, by omega, by omega, by omega, by omega⟩
    rw [hov] at hnoOv; cases hnoOv

private theorem findOverlapWith_sound (a : TgSlice) :
    ∀ (rest : List TgSlice) (wit : TgOverlapWitness), findOverlapWith a rest = some wit →
      ∃ b ∈ rest, a.name = wit.sliceA ∧ b.name = wit.sliceB ∧ a.epoch = wit.epoch ∧ b.epoch = wit.epoch ∧
        (a.isWriter = true ∨ b.isWriter = true) ∧ a.containsByte wit.witnessByte ∧ b.containsByte wit.witnessByte
  | [], _, h => by simp [findOverlapWith] at h
  | b :: rest, wit, h => by
    unfold findOverlapWith at h; split at h
    · rename_i hov; simp only [Option.some.injEq] at h; subst h
      simp only [slicesOverlapB, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, decide_eq_true_eq] at hov
      obtain ⟨⟨hepoch, hwr⟩, haPos, hbPos, h1, h2⟩ := hov
      exact ⟨b, List.mem_cons_self, rfl, rfl, rfl, hepoch.symm, hwr,
        ⟨Nat.le_max_left _ _, Nat.max_lt.mpr ⟨by omega, h2⟩⟩,
        ⟨Nat.le_max_right _ _, Nat.max_lt.mpr ⟨h1, by omega⟩⟩⟩
    · obtain ⟨b', hb', hres⟩ := findOverlapWith_sound a rest wit h
      exact ⟨b', List.mem_cons_of_mem _ hb', hres⟩

private theorem findOverlapInList_sound :
    ∀ (xs : List TgSlice) (wit : TgOverlapWitness), findOverlapInList xs = some wit →
      ∃ (i j : Nat) (hi : i < xs.length) (hj : j < xs.length), i < j ∧
        (xs[i]'hi).name = wit.sliceA ∧ (xs[j]'hj).name = wit.sliceB ∧
        (xs[i]'hi).epoch = wit.epoch ∧ (xs[j]'hj).epoch = wit.epoch ∧
        ((xs[i]'hi).isWriter = true ∨ (xs[j]'hj).isWriter = true) ∧
        (xs[i]'hi).containsByte wit.witnessByte ∧ (xs[j]'hj).containsByte wit.witnessByte
  | [], _, h => by simp [findOverlapInList] at h
  | a :: rest, wit, h => by
    unfold findOverlapInList at h
    cases hf : findOverlapWith a rest with
    | some w' =>
      simp only [hf, Option.orElse_some, Option.some.injEq] at h; subst h
      obtain ⟨b, hbMem, hnA, hnB, heA, heB, hwr, hcA, hcB⟩ := findOverlapWith_sound a rest w' hf
      obtain ⟨j', hj', hget⟩ := List.getElem_of_mem hbMem
      exact ⟨0, j' + 1, by simp, by simp; omega, Nat.zero_lt_succ j', hnA, by simpa [hget] using hnB,
        heA, by simpa [hget] using heB, by simpa [hget] using hwr, hcA, by simpa [hget] using hcB⟩
    | none =>
      simp only [hf, Option.orElse_none] at h
      obtain ⟨i, j, hi, hj, hlt, hnA, hnB, heA, heB, hwr, hcA, hcB⟩ := findOverlapInList_sound rest wit h
      exact ⟨i + 1, j + 1, by simp; omega, by simp; omega, by omega, hnA, hnB, heA, heB, hwr, hcA, hcB⟩

theorem tgSliceOverlap_witness_sound (w : TgWindow) (wit : TgOverlapWitness) (h : findTgSliceOverlap w = some wit) :
    ∃ (i j : Nat) (hi : i < w.slices.length) (hj : j < w.slices.length), i < j ∧
      (w.slices[i]'hi).name = wit.sliceA ∧ (w.slices[j]'hj).name = wit.sliceB ∧
      (w.slices[i]'hi).epoch = wit.epoch ∧ (w.slices[j]'hj).epoch = wit.epoch ∧
      ((w.slices[i]'hi).isWriter = true ∨ (w.slices[j]'hj).isWriter = true) ∧
      (w.slices[i]'hi).containsByte wit.witnessByte ∧ (w.slices[j]'hj).containsByte wit.witnessByte :=
  findOverlapInList_sound w.slices wit h

def TgOverlapWitness.toJson (wit : TgOverlapWitness) : Json :=
  Json.mkObj [("slice_a", .str wit.sliceA), ("slice_b", .str wit.sliceB), ("witness_byte", .num wit.witnessByte), ("epoch", .num wit.epoch)]

def TgWindow.toJson (w : TgWindow) : Json :=
  Json.mkObj [("tg_len", .num w.tgLen), ("num_slices", .num w.slices.length), ("disjoint_ok", .bool (checkTgWindowB w)),
    ("overlap_witness", (findTgSliceOverlap w).map TgOverlapWitness.toJson |>.getD .null)]

end AIRLean.Prove.TgSliceAlias
