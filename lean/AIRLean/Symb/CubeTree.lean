import Std.Tactic.BVDecide.Reflect

/-!
# Cube-and-Conquer Parallel SAT Split-Tree Cover Completeness & Per-Cube LRAT Verifier (`Symb/CubeTree.lean`)

Formalizes parallel Cube-and-Conquer SAT solving (Heule, Kullmann, Wieringa, Biere) on top of
Lean 4's verified `Std.Sat.CNF` and `Std.Tactic.BVDecide.LRAT` checker:
* `CubeTree := leaf id | branch var pos neg` represents a binary variable-splitting tree whose
  leaves partition the boolean assignment space into cubes `C_1, ..., C_k`.
* `cubeTree_covers_all_assignments`: proves that EVERY boolean assignment `assign : Nat → Bool`
  satisfies at least one leaf cube `(id, cube) ∈ tree.cubes`.
* `cubeTree_complete_unsat`: proves that if for every leaf cube `(id, cube) ∈ tree.cubes`,
  `cnf ++ cubeToCnf cube` is UNSAT, then `cnf` itself is UNSAT.
* `checkCubeTreeLratB` + `checkCubeTreeLratB_sound`: decidable per-cube LRAT certificate verifier
  calling Lean's verified `LRAT.check` on each leaf cube independently, proving `cnf.Unsat` with
  zero `sorry` and standard axioms only!
-/

namespace AIRLean.Symb.CubeTree

open Std.Sat
open Std.Tactic.BVDecide

/-- A cube is a conjunction of literals `(var, polarity)` assumed along a root-to-leaf path. -/
abbrev Cube := List (Nat × Bool)

/-- Binary variable-splitting tree partitioning the boolean assignment space into cubes. -/
inductive CubeTree where
  | leaf (id : Nat)
  | branch (var : Nat) (pos neg : CubeTree)
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Enumerate all `(leafId, cube)` pairs from a `CubeTree`, accumulating assumed literals along
each branch (`(var, true)` on `pos`, `(var, false)` on `neg`). -/
def CubeTree.cubesAux (acc : Cube) : CubeTree → List (Nat × Cube)
  | .leaf id => [(id, acc)]
  | .branch var pos neg =>
    pos.cubesAux ((var, true) :: acc) ++ neg.cubesAux ((var, false) :: acc)

/-- All `(leafId, cube)` pairs covering the assignment space of `tree`. -/
def CubeTree.cubes (tree : CubeTree) : List (Nat × Cube) :=
  tree.cubesAux []

/-- Count the number of leaf cubes in `tree`. -/
def CubeTree.numLeaves : CubeTree → Nat
  | .leaf _ => 1
  | .branch _ pos neg => pos.numLeaves + neg.numLeaves

/-- Encode a cube as a `CNF Nat` of unit clauses (`[(v, pol)]` for each `(v, pol) ∈ cube`). -/
def cubeToCnf (cube : Cube) : CNF Nat :=
  ⟨(cube.map fun lit => [lit]).toArray⟩

/-- Semantic satisfaction of a cube under boolean assignment `assign : Nat → Bool`. -/
def cubeSat (assign : Nat → Bool) (cube : Cube) : Prop :=
  ∀ lit ∈ cube, assign lit.1 = lit.2

private theorem cubeTree_cubesAux_covers (assign : Nat → Bool) :
    ∀ (tree : CubeTree) (acc : Cube),
      cubeSat assign acc →
      ∃ entry ∈ tree.cubesAux acc, cubeSat assign entry.2
  | .leaf id, acc, hacc =>
    ⟨(id, acc), List.mem_singleton.mpr rfl, hacc⟩
  | .branch var pos neg, acc, hacc => by
    cases hv : assign var with
    | true =>
      have hpos : cubeSat assign ((var, true) :: acc) := by
        intro lit hlit
        rcases List.mem_cons.mp hlit with rfl | hrest
        · exact hv
        · exact hacc lit hrest
      obtain ⟨entry, hmem, hsat⟩ := cubeTree_cubesAux_covers assign pos ((var, true) :: acc) hpos
      exact ⟨entry, List.mem_append_left _ hmem, hsat⟩
    | false =>
      have hneg : cubeSat assign ((var, false) :: acc) := by
        intro lit hlit
        rcases List.mem_cons.mp hlit with rfl | hrest
        · exact hv
        · exact hacc lit hrest
      obtain ⟨entry, hmem, hsat⟩ := cubeTree_cubesAux_covers assign neg ((var, false) :: acc) hneg
      exact ⟨entry, List.mem_append_right _ hmem, hsat⟩

/-- **Theorem `cubeTree_covers_all_assignments`**: for EVERY `CubeTree` and EVERY boolean
assignment `assign : Nat → Bool`, there exists a leaf `(id, cube) ∈ tree.cubes` satisfied by
`assign`. -/
theorem cubeTree_covers_all_assignments (tree : CubeTree) (assign : Nat → Bool) :
    ∃ entry ∈ tree.cubes, cubeSat assign entry.2 :=
  cubeTree_cubesAux_covers assign tree [] (fun _ h => nomatch h)

private theorem eval_cubeToCnf_of_cubeSat (assign : Nat → Bool) (cube : Cube)
    (hsat : cubeSat assign cube) :
    CNF.eval assign (cubeToCnf cube) = true := by
  unfold cubeToCnf CNF.eval
  rw [Array.all_eq_true_iff_forall_mem]
  intro cl hcl
  have hclList : cl ∈ cube.map (fun lit => [lit]) := List.mem_toArray.mp hcl
  rcases List.mem_map.mp hclList with ⟨lit, hlitMem, rfl⟩
  have hlit : assign lit.1 = lit.2 := hsat lit hlitMem
  simp [CNF.Clause.eval, hlit]

/-- **Theorem `cubeTree_complete_unsat`**: Cube-and-Conquer completeness — if for EVERY leaf
`(id, cube) ∈ tree.cubes`, the augmented CNF `cnf ++ cubeToCnf cube` is unsatisfiable, then
`cnf` itself is unsatisfiable (`cnf.Unsat`). -/
theorem cubeTree_complete_unsat (cnf : CNF Nat) (tree : CubeTree)
    (hleaves : ∀ entry ∈ tree.cubes, (cnf ++ cubeToCnf entry.2).Unsat) :
    cnf.Unsat := by
  intro assign
  obtain ⟨entry, hmem, hcubeSat⟩ := cubeTree_covers_all_assignments tree assign
  have hcubeEval : CNF.eval assign (cubeToCnf entry.2) = true :=
    eval_cubeToCnf_of_cubeSat assign entry.2 hcubeSat
  have hunsat : CNF.eval assign (cnf ++ cubeToCnf entry.2) = false :=
    hleaves entry hmem assign
  rw [CNF.eval_append, hcubeEval, Bool.and_true] at hunsat
  exact hunsat

/-! ## Per-Cube Verified LRAT Proof Bundle Checker -/

/-- Mapping from cube leaf IDs to their LRAT proof action arrays. -/
abbrev CubeProofMap := List (Nat × Array LRAT.IntAction)

/-- Lookup the LRAT proof for cube leaf `id`. -/
def lookupCubeProof (proofs : CubeProofMap) (id : Nat) : Option (Array LRAT.IntAction) :=
  match proofs.find? (fun p => p.1 == id) with
  | some (_, acts) => some acts
  | none => none

/-- Decidable parallel-cube LRAT verifier: checks that every leaf `(id, cube) ∈ tree.cubes` has a
valid Lean-verified `LRAT.check` proof refuting `cnf ++ cubeToCnf cube`. -/
def checkCubeTreeLratB (cnf : CNF Nat) (tree : CubeTree) (proofs : CubeProofMap) : Bool :=
  tree.cubes.all fun (id, cube) =>
    match lookupCubeProof proofs id with
    | some acts => LRAT.check acts (cnf ++ cubeToCnf cube)
    | none => false

/-- **Theorem `checkCubeTreeLratB_sound`**: if `checkCubeTreeLratB cnf tree proofs = true`,
then `cnf` is unsatisfiable (`cnf.Unsat`). -/
theorem checkCubeTreeLratB_sound (cnf : CNF Nat) (tree : CubeTree) (proofs : CubeProofMap)
    (h : checkCubeTreeLratB cnf tree proofs = true) :
    cnf.Unsat := by
  apply cubeTree_complete_unsat cnf tree
  intro entry hmem
  unfold checkCubeTreeLratB at h
  have hentry := (List.all_eq_true.mp h) entry hmem
  cases hlk : lookupCubeProof proofs entry.1 with
  | none =>
    simp [hlk] at hentry
  | some acts =>
    simp only [hlk] at hentry
    exact LRAT.check_sound acts (cnf ++ cubeToCnf entry.2) hentry

end AIRLean.Symb.CubeTree
