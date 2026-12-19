import Std.Data.HashMap
import AIRLean.Access.AccessSets

/-!
# The grouping `accesscheck` does, proved

`AccessSets.lean` proves the per-address checks (`safeB`, `crossB`) equal to the race
conditions. `accesscheck` (`lean/Cmd/Cmd/AccessCheck.lean`) first has to build the per-address lists from
the table: every line is an access of `size` bytes, and each byte goes to the list of its key in
a hash map. This file holds that grouping and the selection of the keys to report, and proves:

* `mem_badU`: a key is reported as `u` exactly when the accesses of the table to that byte of
  that barrier interval, in table order (`accsOf`), are not `Safe`;
* `mem_badD`: a device byte is reported as `d` exactly when its accesses across threadgroups
  (`devOf`, with the threadgroup as the thread) are not `CrossOK`.

A key holds the address space as well as the store id, so two stores of different spaces that
happen to share an id are never pooled (pooling could turn a failing `LastSame` into a passing
one). Not proved: reading and splitting the text lines and decoding the hex value
(`Cmd/AccessCheck.lean`), which `tests/lean/test_lean.py` and `tests/lean/test_lean_group.py` exercise.
-/

namespace AIRLean.AccessSets
open Std

/-- One parsed table line: `size` bytes from `off` in store `store` of address space `space`, by
thread `th` of threadgroup `tg` in barrier interval `ep`; `val i` is byte `i` of the value
written. -/
structure Line where
  tg : Nat
  ep : Nat
  space : Nat
  store : Nat
  off : Nat
  size : Nat
  kind : Kind
  val : Nat → Nat
  th : Nat

/-- A byte of one barrier interval of one threadgroup: `(tg, ep, space, store, byte)`. -/
abbrev IKey := Nat × Nat × Nat × Nat × Nat
/-- A device byte: `(store, byte)`. -/
abbrev DKey := Nat × Nat

/-- The line's accesses, one per byte, keyed by interval byte. -/
def Line.ivAccs (r : Line) : List (IKey × Acc) :=
  (List.range r.size).map fun i => ((r.tg, r.ep, r.space, r.store, r.off + i), ⟨r.th, r.kind, r.val i⟩)

/-- The line's device accesses, keyed by device byte, with the threadgroup as the thread. -/
def Line.devAccs (r : Line) : List (DKey × Acc) :=
  if r.space = 1 then
    (List.range r.size).map fun i => ((r.store, r.off + i), ⟨r.tg, r.kind, r.val i⟩)
  else []

/-- The accesses of key `k` in a list of keyed accesses, in order. -/
def at? {κ : Type} [BEq κ] (ps : List (κ × Acc)) (k : κ) : List Acc :=
  (ps.filter (·.1 == k)).map (·.2)

/-- **The specification**: the accesses of the table to interval byte `k`, in table order. -/
def accsOf (rows : List Line) (k : IKey) : List Acc := at? (rows.flatMap Line.ivAccs) k

/-- The accesses of the table to device byte `k` across threadgroups, in table order. -/
def devOf (rows : List Line) (k : DKey) : List Acc := at? (rows.flatMap Line.devAccs) k

/-! ## The executable -/

section Exec
variable {κ : Type} [BEq κ] [Hashable κ]

/-- Append an access to a key's list. -/
@[inline] def pushAcc (a : Acc) (l : Option (Array Acc)) : Option (Array Acc) :=
  some ((l.getD #[]).push a)

/-- Add keyed accesses to the map, in order. -/
def addAll (m : HashMap κ (Array Acc)) (ps : List (κ × Acc)) : HashMap κ (Array Acc) :=
  ps.foldl (fun m p => m.alter p.1 (pushAcc p.2)) m

/-- The keys whose list fails `chk`. -/
def bad (chk : List Acc → Bool) (m : HashMap κ (Array Acc)) : List κ :=
  m.fold (fun out k l => if chk l.toList then out else k :: out) []

end Exec

/-- The interval table of a whole access table (`accesscheck` adds line by line: `addAll` on
`ivAccs`, which is this fold by `List.foldl_append`). -/
def ivTable (rows : List Line) : HashMap IKey (Array Acc) := addAll ∅ (rows.flatMap Line.ivAccs)

def devTable (rows : List Line) : HashMap DKey (Array Acc) := addAll ∅ (rows.flatMap Line.devAccs)

/-! ## Proofs -/

section Proofs
variable {κ : Type} [BEq κ] [Hashable κ] [LawfulBEq κ]

omit [LawfulBEq κ] in
theorem addAll_append (m : HashMap κ (Array Acc)) (p q : List (κ × Acc)) :
    addAll m (p ++ q) = addAll (addAll m p) q := List.foldl_append ..

theorem getD_addAll (k : κ) : ∀ (ps : List (κ × Acc)) (m : HashMap κ (Array Acc)),
    ((addAll m ps).getD k #[]).toList = (m.getD k #[]).toList ++ at? ps k
  | [], m => by simp [addAll, at?]
  | p :: ps, m => by
    have ih := getD_addAll k ps (m.alter p.1 (pushAcc p.2))
    simp only [addAll, List.foldl_cons] at ih ⊢
    rw [ih, HashMap.getD_alter]
    by_cases h : p.1 = k
    · subst h
      simp [at?, pushAcc, HashMap.getD_eq_getD_getElem?]
    · have h' : (p.1 == k) = false := by simpa using h
      simp [at?, h']

omit [BEq κ] [Hashable κ] [LawfulBEq κ] in
theorem mem_foldl_bad (chk : List Acc → Bool) (k : κ) :
    ∀ (l : List (κ × Array Acc)) (out : List κ),
      k ∈ l.foldl (fun out b => if chk b.2.toList then out else b.1 :: out) out ↔
        k ∈ out ∨ ∃ a, (k, a) ∈ l ∧ chk a.toList = false
  | [], out => by simp
  | b :: l, out => by
    rw [List.foldl_cons, mem_foldl_bad chk k l]
    by_cases hb : chk b.2.toList
    · simp only [hb, ite_true, List.mem_cons]
      constructor
      · rintro (h | ⟨a, h1, h2⟩)
        · exact Or.inl h
        · exact Or.inr ⟨a, Or.inr h1, h2⟩
      · rintro (h | ⟨a, h1 | h1, h2⟩)
        · exact Or.inl h
        · cases h1; simp [hb] at h2
        · exact Or.inr ⟨a, h1, h2⟩
    · simp only [hb, Bool.false_eq_true, ite_false, List.mem_cons]
      constructor
      · rintro ((h | h) | ⟨a, h1, h2⟩)
        · exact Or.inr ⟨b.2, Or.inl (by rw [h]), by simpa using hb⟩
        · exact Or.inl h
        · exact Or.inr ⟨a, Or.inr h1, h2⟩
      · rintro (h | ⟨a, h1 | h1, h2⟩)
        · exact Or.inl (Or.inr h)
        · cases h1; exact Or.inl (Or.inl rfl)
        · exact Or.inr ⟨a, h1, h2⟩

/-- A key is reported exactly when its list fails the check, provided the empty list passes
(keys without accesses are not in the map). -/
theorem mem_bad {chk : List Acc → Bool} (h0 : chk [] = true) (m : HashMap κ (Array Acc)) (k : κ) :
    k ∈ bad chk m ↔ chk (m.getD k #[]).toList = false := by
  unfold bad
  rw [HashMap.fold_eq_foldl_toList, mem_foldl_bad]
  simp only [List.not_mem_nil, false_or, HashMap.mem_toList_iff_getElem?_eq_some,
    HashMap.getD_eq_getD_getElem?]
  constructor
  · rintro ⟨a, ha, hc⟩
    simpa [ha] using hc
  · intro hc
    cases hk : m[k]? with
    | none => simp [hk, h0] at hc
    | some a => exact ⟨a, rfl, by simpa [hk] using hc⟩

/-- **`accesscheck`'s `u` lines.** A byte of a barrier interval is reported exactly when the
table's accesses to it, in table order, are not `Safe`. -/
theorem mem_badU (rows : List Line) (k : IKey) :
    k ∈ bad safeB (ivTable rows) ↔ ¬ Safe (accsOf rows k) := by
  rw [mem_bad (by decide), ivTable, getD_addAll, ← safeB_iff]
  simp [accsOf, HashMap.getD_empty]

/-- **`accesscheck`'s `d` lines.** A device byte is reported exactly when the table's accesses
to it across threadgroups are not `CrossOK`. -/
theorem mem_badD (rows : List Line) (k : DKey) :
    k ∈ bad crossB (devTable rows) ↔ ¬ CrossOK (devOf rows k) := by
  rw [mem_bad (by decide), devTable, getD_addAll, ← crossB_iff]
  simp [devOf, HashMap.getD_empty]

/-- No `u` line: every byte of every interval passes `Safe`. -/
theorem badU_nil (rows : List Line) : bad safeB (ivTable rows) = [] ↔ ∀ k, Safe (accsOf rows k) := by
  constructor
  · intro h k
    exact Classical.byContradiction fun hs => by simpa [h] using (mem_badU rows k).mpr hs
  · intro h
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro k hk
    exact (mem_badU rows k).mp hk (h k)

end Proofs

end AIRLean.AccessSets
