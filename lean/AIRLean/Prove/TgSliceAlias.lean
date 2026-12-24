import Lean.Data.Json

/-!
# Unified Dynamic Threadgroup Window & Intra-Allocation Slice-Alias Prover

Models a single dynamic threadgroup buffer (`threadgroup(0)` of length `tgLen` bytes) carved into
logical slices `{name, base, size, align, epoch, access}` (e.g., tiled GEMM `As` / `Bs` / scratch
slices sharing one `setThreadgroupMemoryLength` allocation).

* **Window Verification (`checkTgWindowB`)**: checks that every slice stays inside `[0, tgLen]`,
  meets its alignment requirement (`align > 0 ∧ align ∣ base`), and that no two distinct slices in
  the same barrier epoch with at least one writer overlap in bytes (`tgSlices_disjoint_no_alias`).
* **Constructive Overlap Witness (`findTgSliceOverlap`)**: when any distinct same-epoch pair with
  a writer overlaps, emits the concrete shared byte offset `witnessByte = max a.base b.base`
  strictly inside BOTH slices (`tgSliceOverlap_witness_sound`).

All definitions are total (0 `partial def`, 0 `sorry`, standard 3 axioms only).
-/

namespace AIRLean.Prove.TgSliceAlias

open Lean (Json)

/-- Access mode of a logical slice within `threadgroup(0)`. -/
inductive SliceAccess where
  | readOnly
  | writeOnly
  | readWrite
  deriving Repr, DecidableEq, Inhabited

/-- A logical slice carved out of `threadgroup(0)` covering `[base, base + size)`. -/
structure TgSlice where
  name   : String
  base   : Nat
  size   : Nat
  align  : Nat := 1
  epoch  : Nat := 0
  access : SliceAccess := .readWrite
  deriving Repr, DecidableEq, Inhabited

/-- Dynamic threadgroup memory window of total byte length `tgLen` partitioned into `slices`. -/
structure TgWindow where
  tgLen  : Nat
  slices : List TgSlice
  deriving Repr, DecidableEq, Inhabited

/-- Exclusive upper byte offset of slice `s`. -/
def TgSlice.byteEnd (s : TgSlice) : Nat :=
  s.base + s.size

/-- Whether slice `s` writes bytes. -/
def TgSlice.isWriter (s : TgSlice) : Bool :=
  s.access != .readOnly

/-- Byte membership predicate `off ∈ [s.base, s.base + s.size)`. -/
def TgSlice.containsByte (s : TgSlice) (off : Nat) : Prop :=
  s.base ≤ off ∧ off < s.base + s.size

/-- Decidable bounds check against `tgLen`. -/
def TgSlice.inBoundsB (tgLen : Nat) (s : TgSlice) : Bool :=
  decide (s.base + s.size ≤ tgLen)

/-- Decidable alignment check (`align > 0` and `base % align = 0`). -/
def TgSlice.alignedB (s : TgSlice) : Bool :=
  decide (0 < s.align ∧ s.base % s.align = 0)

/-- Decidable conflict/overlap test between two slices: same barrier epoch, at least one writer,
both non-empty, and byte intervals `[a.base, a.byteEnd)` and `[b.base, b.byteEnd)` intersect. -/
def slicesOverlapB (a b : TgSlice) : Bool :=
  (a.epoch == b.epoch) &&
  (a.isWriter || b.isWriter) &&
  decide (0 < a.size ∧ 0 < b.size ∧ a.base < b.base + b.size ∧ b.base < a.base + a.size)

/-- Constructive overlap witness naming both slices, the shared barrier epoch, and an exact
concrete byte offset `witnessByte` lying inside BOTH slices. -/
structure TgOverlapWitness where
  sliceA      : String
  sliceB      : String
  witnessByte : Nat
  epoch       : Nat
  deriving Repr, DecidableEq, Inhabited

/-- Check whether slice `a` overlaps any slice in `rest`, returning a constructive witness. -/
def findOverlapWith (a : TgSlice) : List TgSlice → Option TgOverlapWitness
  | [] => none
  | b :: rest =>
    if slicesOverlapB a b then
      some {
        sliceA := a.name
        sliceB := b.name
        witnessByte := Nat.max a.base b.base
        epoch := a.epoch
      }
    else
      findOverlapWith a rest

/-- Scan all distinct-index pairs `(i < j)` in `slices` for an intra-allocation slice alias. -/
def findOverlapInList : List TgSlice → Option TgOverlapWitness
  | [] => none
  | a :: rest =>
    match findOverlapWith a rest with
    | some w => some w
    | none => findOverlapInList rest

/-- Find a constructive intra-allocation overlap witness in `w`. -/
def findTgSliceOverlap (w : TgWindow) : Option TgOverlapWitness :=
  findOverlapInList w.slices

/-- Check that every distinct pair `(i < j)` in `slices` is conflict-free. -/
def allPairsDisjointB : List TgSlice → Bool
  | [] => true
  | a :: rest => rest.all (fun b => !slicesOverlapB a b) && allPairsDisjointB rest

/-- **Unified Dynamic Threadgroup Window Verifier**:
every slice is in bounds of `w.tgLen`, properly aligned, and pairwise alias-free within each
barrier epoch (whenever at least one slice writes). -/
def checkTgWindowB (w : TgWindow) : Bool :=
  w.slices.all (fun s => s.inBoundsB w.tgLen && s.alignedB) &&
  allPairsDisjointB w.slices

/-! ## Soundness Proofs -/

private theorem slicesOverlapB_symm (a b : TgSlice) :
    slicesOverlapB a b = slicesOverlapB b a := by
  apply Bool.eq_iff_iff.mpr
  unfold slicesOverlapB
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨heq, hwr⟩, h1, h2, h3, h4⟩
    exact ⟨⟨heq.symm, hwr.symm⟩, h2, h1, h4, h3⟩
  · rintro ⟨⟨heq, hwr⟩, h1, h2, h3, h4⟩
    exact ⟨⟨heq.symm, hwr.symm⟩, h2, h1, h4, h3⟩

private theorem allPairsDisjointB_indexed :
    ∀ (xs : List TgSlice), allPairsDisjointB xs = true →
      ∀ (i j : Nat) (hi : i < xs.length) (hj : j < xs.length), i < j →
        slicesOverlapB (xs[i]'hi) (xs[j]'hj) = false
  | [], _, _, _, hi, _, _ => absurd hi (Nat.not_lt_zero _)
  | a :: rest, h, i, j, hi, hj, hlt => by
    simp only [allPairsDisjointB, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at h
    cases i with
    | zero =>
      cases j with
      | zero => omega
      | succ j' =>
        have hj' : j' < rest.length := by simp at hj; omega
        exact h.1 (rest[j']'hj') (List.getElem_mem hj')
    | succ i' =>
      cases j with
      | zero => omega
      | succ j' =>
        have hi' : i' < rest.length := by simp at hi; omega
        have hj' : j' < rest.length := by simp at hj; omega
        exact allPairsDisjointB_indexed rest h.2 i' j' hi' hj' (by omega)

/-- **Headline Theorem 1 (`tgSlices_disjoint_no_alias`)**:
if `checkTgWindowB w = true`, then:
1. Every slice `s ∈ w.slices` satisfies `s.base + s.size ≤ w.tgLen` (in bounds) and
   `0 < s.align ∧ s.align ∣ s.base` (properly aligned).
2. For EVERY pair of distinct slice indices `i ≠ j` in `w.slices` sharing the same barrier epoch
   with at least one writer, NO byte offset `off : Nat` belongs to both slices
   (`¬ (s_i.containsByte off ∧ s_j.containsByte off)`). -/
theorem tgSlices_disjoint_no_alias (w : TgWindow) (h : checkTgWindowB w = true) :
    (∀ s ∈ w.slices, s.base + s.size ≤ w.tgLen ∧ 0 < s.align ∧ s.align ∣ s.base) ∧
    (∀ (i j : Nat) (hi : i < w.slices.length) (hj : j < w.slices.length), i ≠ j →
      (w.slices[i]'hi).epoch = (w.slices[j]'hj).epoch →
      ((w.slices[i]'hi).isWriter = true ∨ (w.slices[j]'hj).isWriter = true) →
      ∀ off : Nat, ¬ ((w.slices[i]'hi).containsByte off ∧ (w.slices[j]'hj).containsByte off)) := by
  unfold checkTgWindowB at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨hmeta, hdisj⟩ := h
  constructor
  · intro s hs
    have hm := hmeta s hs
    simp only [Bool.and_eq_true, TgSlice.inBoundsB, TgSlice.alignedB, decide_eq_true_eq] at hm
    exact ⟨hm.1, hm.2.1, Nat.dvd_of_mod_eq_zero hm.2.2⟩
  · intro i j hi hj hne hepoch hwr off ⟨hc1, hc2⟩
    have hnoOv : slicesOverlapB (w.slices[i]'hi) (w.slices[j]'hj) = false := by
      rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
      · exact allPairsDisjointB_indexed w.slices hdisj i j hi hj hlt
      · rw [slicesOverlapB_symm]
        exact allPairsDisjointB_indexed w.slices hdisj j i hj hi hgt
    unfold TgSlice.containsByte at hc1 hc2
    have hov : slicesOverlapB (w.slices[i]'hi) (w.slices[j]'hj) = true := by
      unfold slicesOverlapB
      simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, decide_eq_true_eq]
      exact ⟨⟨hepoch, hwr⟩, by omega, by omega, by omega, by omega⟩
    rw [hov] at hnoOv
    cases hnoOv

private theorem findOverlapWith_sound (a : TgSlice) :
    ∀ (rest : List TgSlice) (wit : TgOverlapWitness),
      findOverlapWith a rest = some wit →
      ∃ b ∈ rest,
        a.name = wit.sliceA ∧ b.name = wit.sliceB ∧
        a.epoch = wit.epoch ∧ b.epoch = wit.epoch ∧
        (a.isWriter = true ∨ b.isWriter = true) ∧
        a.containsByte wit.witnessByte ∧ b.containsByte wit.witnessByte
  | [], _, h => by simp [findOverlapWith] at h
  | b :: rest, wit, h => by
    unfold findOverlapWith at h
    split at h
    · rename_i hov
      simp only [Option.some.injEq] at h
      subst h
      unfold slicesOverlapB at hov
      simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, decide_eq_true_eq] at hov
      obtain ⟨⟨hepoch, hwr⟩, haPos, hbPos, h1, h2⟩ := hov
      refine ⟨b, List.mem_cons_self, rfl, rfl, rfl, hepoch.symm, hwr, ?_, ?_⟩
      · unfold TgSlice.containsByte
        have hle : a.base ≤ Nat.max a.base b.base := Nat.le_max_left _ _
        have hlt : Nat.max a.base b.base < a.base + a.size := Nat.max_lt.mpr ⟨by omega, h2⟩
        exact ⟨hle, hlt⟩
      · unfold TgSlice.containsByte
        have hle : b.base ≤ Nat.max a.base b.base := Nat.le_max_right _ _
        have hlt : Nat.max a.base b.base < b.base + b.size := Nat.max_lt.mpr ⟨h1, by omega⟩
        exact ⟨hle, hlt⟩
    · obtain ⟨b', hb', hres⟩ := findOverlapWith_sound a rest wit h
      exact ⟨b', List.mem_cons_of_mem _ hb', hres⟩

private theorem findOverlapInList_sound :
    ∀ (xs : List TgSlice) (wit : TgOverlapWitness),
      findOverlapInList xs = some wit →
      ∃ (i j : Nat) (hi : i < xs.length) (hj : j < xs.length),
        i < j ∧
        (xs[i]'hi).name = wit.sliceA ∧
        (xs[j]'hj).name = wit.sliceB ∧
        (xs[i]'hi).epoch = wit.epoch ∧
        (xs[j]'hj).epoch = wit.epoch ∧
        ((xs[i]'hi).isWriter = true ∨ (xs[j]'hj).isWriter = true) ∧
        (xs[i]'hi).containsByte wit.witnessByte ∧
        (xs[j]'hj).containsByte wit.witnessByte
  | [], _, h => by simp [findOverlapInList] at h
  | a :: rest, wit, h => by
    unfold findOverlapInList at h
    cases hf : findOverlapWith a rest with
    | some w' =>
      rw [hf] at h
      simp only [Option.some.injEq] at h
      subst h
      obtain ⟨b, hbMem, hnA, hnB, heA, heB, hwr, hcA, hcB⟩ := findOverlapWith_sound a rest w' hf
      obtain ⟨j', hj', hget⟩ := List.getElem_of_mem hbMem
      have hi : 0 < (a :: rest).length := by simp
      have hj : j' + 1 < (a :: rest).length := by simp; omega
      refine ⟨0, j' + 1, hi, hj, Nat.zero_lt_succ j', hnA, ?_, heA, ?_, ?_, hcA, ?_⟩
      · simpa [hget] using hnB
      · simpa [hget] using heB
      · simpa [hget] using hwr
      · simpa [hget] using hcB
    | none =>
      rw [hf] at h
      obtain ⟨i, j, hi, hj, hlt, hnA, hnB, heA, heB, hwr, hcA, hcB⟩ :=
        findOverlapInList_sound rest wit h
      exact ⟨i + 1, j + 1, by simp; omega, by simp; omega, by omega,
        hnA, hnB, heA, heB, hwr, hcA, hcB⟩

/-- **Headline Theorem 2 (`tgSliceOverlap_witness_sound`)**:
if `findTgSliceOverlap w = some wit`, then there exist two distinct slices `i < j` in `w.slices`
matching `wit.sliceA`, `wit.sliceB`, and `wit.epoch`, with at least one writer, such that the
concrete byte offset `wit.witnessByte` lies strictly inside BOTH slices. -/
theorem tgSliceOverlap_witness_sound (w : TgWindow) (wit : TgOverlapWitness)
    (h : findTgSliceOverlap w = some wit) :
    ∃ (i j : Nat) (hi : i < w.slices.length) (hj : j < w.slices.length),
      i < j ∧
      (w.slices[i]'hi).name = wit.sliceA ∧
      (w.slices[j]'hj).name = wit.sliceB ∧
      (w.slices[i]'hi).epoch = wit.epoch ∧
      (w.slices[j]'hj).epoch = wit.epoch ∧
      ((w.slices[i]'hi).isWriter = true ∨ (w.slices[j]'hj).isWriter = true) ∧
      (w.slices[i]'hi).containsByte wit.witnessByte ∧
      (w.slices[j]'hj).containsByte wit.witnessByte :=
  findOverlapInList_sound w.slices wit h

/-! ## JSON Serialization -/

def TgOverlapWitness.toJson (wit : TgOverlapWitness) : Json :=
  Json.mkObj [
    ("slice_a", Json.str wit.sliceA),
    ("slice_b", Json.str wit.sliceB),
    ("witness_byte", Json.num wit.witnessByte),
    ("epoch", Json.num wit.epoch)
  ]

def TgWindow.toJson (w : TgWindow) : Json :=
  Json.mkObj [
    ("tg_len", Json.num w.tgLen),
    ("num_slices", Json.num w.slices.length),
    ("disjoint_ok", Json.bool (checkTgWindowB w)),
    ("overlap_witness", match findTgSliceOverlap w with
      | none => Json.null
      | some wit => wit.toJson)
  ]

end AIRLean.Prove.TgSliceAlias
