import Std.Tactic.BVDecide.Reflect

/-!
# Cube-and-Conquer Parallel SAT Split-Tree Cover Completeness & Per-Cube LRAT Verifier

Binary variable-splitting trees (`CubeTree`) with assignment cover completeness
(`cubeTree_covers_all_assignments`, `cubeTree_complete_unsat`) and per-cube LRAT verification
(`checkCubeTreeLratB`, `checkCubeTreeLratB_sound`).
-/

namespace AIRLean.Symb.CubeTree
open Std.Sat Std.Tactic.BVDecide

abbrev Cube := List (Nat × Bool)

inductive CubeTree where
  | leaf (id : Nat)
  | branch (var : Nat) (pos neg : CubeTree)
  deriving Repr, BEq, DecidableEq, Inhabited

def CubeTree.cubesAux (acc : Cube) : CubeTree → List (Nat × Cube)
  | .leaf id => [(id, acc)]
  | .branch var pos neg => pos.cubesAux ((var, true) :: acc) ++ neg.cubesAux ((var, false) :: acc)

def CubeTree.cubes (tree : CubeTree) : List (Nat × Cube) := tree.cubesAux []

def CubeTree.numLeaves : CubeTree → Nat
  | .leaf _ => 1 | .branch _ pos neg => pos.numLeaves + neg.numLeaves

def cubeToCnf (cube : Cube) : CNF Nat := ⟨(cube.map fun lit => [lit]).toArray⟩
def cubeSat (assign : Nat → Bool) (cube : Cube) : Prop := ∀ lit ∈ cube, assign lit.1 = lit.2

private theorem cubeTree_cubesAux_covers (assign : Nat → Bool) :
    ∀ (tree : CubeTree) (acc : Cube), cubeSat assign acc →
      ∃ entry ∈ tree.cubesAux acc, cubeSat assign entry.2
  | .leaf id, acc, hacc => ⟨(id, acc), List.mem_singleton.mpr rfl, hacc⟩
  | .branch var pos neg, acc, hacc => by
    have hcons : ∀ b, assign var = b → cubeSat assign ((var, b) :: acc) := fun b hv lit hlit =>
      (List.mem_cons.mp hlit).elim (fun h => h ▸ hv) (hacc lit)
    cases hv : assign var
    · obtain ⟨e, hm, hs⟩ := cubeTree_cubesAux_covers assign neg _ (hcons false hv)
      exact ⟨e, List.mem_append_right _ hm, hs⟩
    · obtain ⟨e, hm, hs⟩ := cubeTree_cubesAux_covers assign pos _ (hcons true hv)
      exact ⟨e, List.mem_append_left _ hm, hs⟩

theorem cubeTree_covers_all_assignments (tree : CubeTree) (assign : Nat → Bool) :
    ∃ entry ∈ tree.cubes, cubeSat assign entry.2 :=
  cubeTree_cubesAux_covers assign tree [] (fun _ h => nomatch h)

private theorem eval_cubeToCnf_of_cubeSat (assign : Nat → Bool) (cube : Cube)
    (hsat : cubeSat assign cube) : CNF.eval assign (cubeToCnf cube) = true := by
  unfold cubeToCnf CNF.eval; rw [Array.all_eq_true_iff_forall_mem]; intro cl hcl
  rcases List.mem_map.mp (List.mem_toArray.mp hcl) with ⟨lit, hlitMem, rfl⟩
  simp [CNF.Clause.eval, hsat lit hlitMem]

theorem cubeTree_complete_unsat (cnf : CNF Nat) (tree : CubeTree)
    (hleaves : ∀ entry ∈ tree.cubes, (cnf ++ cubeToCnf entry.2).Unsat) : cnf.Unsat := fun assign => by
  obtain ⟨entry, hmem, hcubeSat⟩ := cubeTree_covers_all_assignments tree assign
  have hunsat := hleaves entry hmem assign
  rwa [CNF.eval_append, eval_cubeToCnf_of_cubeSat assign entry.2 hcubeSat, Bool.and_true] at hunsat

/-! ## Per-Cube Verified LRAT Proof Bundle Checker -/

abbrev CubeProofMap := List (Nat × Array LRAT.IntAction)

def lookupCubeProof (proofs : CubeProofMap) (id : Nat) : Option (Array LRAT.IntAction) :=
  (proofs.find? (·.1 == id)).map (·.2)

def checkCubeTreeLratB (cnf : CNF Nat) (tree : CubeTree) (proofs : CubeProofMap) : Bool :=
  tree.cubes.all fun (id, cube) => match lookupCubeProof proofs id with
    | some acts => LRAT.check acts (cnf ++ cubeToCnf cube) | none => false

theorem checkCubeTreeLratB_sound (cnf : CNF Nat) (tree : CubeTree) (proofs : CubeProofMap)
    (h : checkCubeTreeLratB cnf tree proofs = true) : cnf.Unsat :=
  cubeTree_complete_unsat cnf tree fun entry hmem => by
    have hentry := List.all_eq_true.mp h entry hmem
    cases hlk : lookupCubeProof proofs entry.1 with
    | none => simp [hlk] at hentry
    | some acts => simp only [hlk] at hentry; exact LRAT.check_sound acts _ hentry

end AIRLean.Symb.CubeTree
