import Std.Data.HashMap
import AIRLean.Access.AccessSets

/-!
# Per-address access table grouping and soundness (`AIRLean.Access.AccessGroup`)
-/

namespace AIRLean.AccessSets
open Std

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

abbrev IKey := Nat × Nat × Nat × Nat × Nat
abbrev DKey := Nat × Nat

def Line.ivAccs (r : Line) : List (IKey × Acc) :=
  (List.range r.size).map fun i => ((r.tg, r.ep, r.space, r.store, r.off + i), ⟨r.th, r.kind, r.val i⟩)

def Line.devAccs (r : Line) : List (DKey × Acc) :=
  if r.space = 1 then (List.range r.size).map fun i => ((r.store, r.off + i), ⟨r.tg, r.kind, r.val i⟩) else []

def at? {κ : Type} [BEq κ] (ps : List (κ × Acc)) (k : κ) : List Acc :=
  (ps.filter (·.1 == k)).map (·.2)

def accsOf (rows : List Line) (k : IKey) : List Acc := at? (rows.flatMap Line.ivAccs) k
def devOf (rows : List Line) (k : DKey) : List Acc := at? (rows.flatMap Line.devAccs) k

/-! ## The executable -/

section Exec
variable {κ : Type} [BEq κ] [Hashable κ]

@[inline] def pushAcc (a : Acc) (l : Option (Array Acc)) : Option (Array Acc) :=
  some ((l.getD #[]).push a)

def addAll (m : HashMap κ (Array Acc)) (ps : List (κ × Acc)) : HashMap κ (Array Acc) :=
  ps.foldl (fun m p => m.alter p.1 (pushAcc p.2)) m

def bad (chk : List Acc → Bool) (m : HashMap κ (Array Acc)) : List κ :=
  m.fold (fun out k l => if chk l.toList then out else k :: out) []

end Exec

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
    · subst h; simp [at?, pushAcc, HashMap.getD_eq_getD_getElem?]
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
    by_cases hb : chk b.2.toList = true <;>
      simp only [hb, Bool.false_eq_true, ite_true, ite_false, List.mem_cons] <;> grind

theorem mem_bad {chk : List Acc → Bool} (h0 : chk [] = true) (m : HashMap κ (Array Acc)) (k : κ) :
    k ∈ bad chk m ↔ chk (m.getD k #[]).toList = false := by
  unfold bad; rw [HashMap.fold_eq_foldl_toList, mem_foldl_bad]
  simp only [List.not_mem_nil, false_or, HashMap.mem_toList_iff_getElem?_eq_some, HashMap.getD_eq_getD_getElem?]
  constructor
  · rintro ⟨a, ha, hc⟩; simpa [ha] using hc
  · intro hc; cases hk : m[k]? with
    | none => simp [hk, h0] at hc
    | some a => exact ⟨a, rfl, by simpa [hk] using hc⟩

theorem mem_badU (rows : List Line) (k : IKey) :
    k ∈ bad safeB (ivTable rows) ↔ ¬ Safe (accsOf rows k) := by
  rw [mem_bad (by decide), ivTable, getD_addAll, ← safeB_iff]; simp [accsOf, HashMap.getD_empty]

theorem mem_badD (rows : List Line) (k : DKey) :
    k ∈ bad crossB (devTable rows) ↔ ¬ CrossOK (devOf rows k) := by
  rw [mem_bad (by decide), devTable, getD_addAll, ← crossB_iff]; simp [devOf, HashMap.getD_empty]

theorem badU_nil (rows : List Line) : bad safeB (ivTable rows) = [] ↔ ∀ k, Safe (accsOf rows k) := by
  simp [List.eq_nil_iff_forall_not_mem, mem_badU]

end Proofs
end AIRLean.AccessSets
