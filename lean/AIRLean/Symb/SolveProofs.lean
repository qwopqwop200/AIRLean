import AIRLean.Symb.Solve
import AIRLean.Symb.Simp
import AIRLean.Symb.DivFact
import AIRLean.Prove.Prune

/-!
# Soundness proofs for `AIRLean.Symb.Solve`

Soundness theorems for `Prog.optProg`, `checkProof`, and `checkProofWithFallback`, decoupled from
the runtime definitions in `AIRLean.Symb.Solve`.
-/

namespace AIRLean.Symb
open Std.Tactic.BVDecide Std.Sat

theorem Prog.prune_wf (p : Prog) (hwf : p.wf = true) :
    (AIRLean.Prove.prune p.nodes p.goal).1.wf = true :=
  AIRLean.Prove.prune_wf p.nodes p.goal
    (fun k hk => let h := p.wf_node hwf k hk; ⟨h.1, h.2.1, h.2.2.1⟩)
    (p.wf_goal hwf)
    (fun k hk => (p.wf_node hwf k hk).2.2.2)

theorem Prog.holds_of_prune (p : Prog) (hwf : p.wf = true)
    (hall : ∀ env, (AIRLean.Prove.prune p.nodes p.goal).1.holds env) : ∀ env, p.holds env := by
  intro env
  exact AIRLean.Prove.prune_sound p.nodes p.goal (getA (p.vals env))
    (fun k hk => let h := p.wf_node hwf k hk; ⟨h.1, h.2.1, h.2.2.1⟩)
    (p.wf_goal hwf)
    (fun k hk => p.width_eq hwf env k hk)
    (fun k hk hnv => by
      rw [p.vals_eq hwf env k hk, AIRLean.Prove.Node.sem_env _ hnv k k env (fun _ => 0)])
    hall

theorem Prog.optProg_sound (p : Prog) (hwf : p.wf = true) :
    p.optProg.1.wf = true ∧ ((∀ env, p.optProg.1.holds env) → ∀ env, p.holds env) := by
  unfold Prog.optProg
  have h1 := p.simpProg_wf hwf
  have h2 := p.simpProg.prune_wf h1
  obtain ⟨h3, hdiv⟩ := (AIRLean.Prove.prune p.simpProg.nodes p.simpProg.goal).1.holds_of_withDivFacts h2
  refine ⟨h3, fun hall env => ?_⟩
  exact p.holds_of_simpProg hwf env
    (p.simpProg.holds_of_prune h1 (fun env' => hdiv env' (hall env')) env)

/-- Soundness of `solve`'s constant-true short-circuit on `optProg`. -/
theorem Prog.holds_of_opt_imm (p : Prog) (hwf : p.wf = true) {v : Nat}
    (hrep : p.optProg.1.goal.rep p.optProg.1.simp.reps = .imm v)
    (hv : (v % 2 == 1) = true) : ∀ env, p.holds env := by
  obtain ⟨hw, hh⟩ := p.optProg_sound hwf
  exact hh (holds_of_simp_imm p.optProg.1 hw hrep hv)

/-- Soundness of `solve`'s LRAT check on `optProg` (simplify → COI prune → `withDivFacts` →
simplify → bit-blast). -/
theorem Prog.holds_of_check_opt (p : Prog) (hwf : p.wf = true) (proof : Array LRAT.IntAction)
    (h : LRAT.check proof p.optProg.1.cnfS = true) : ∀ env, p.holds env := by
  obtain ⟨hw, hh⟩ := p.optProg_sound hwf
  exact hh (holds_of_check_simp p.optProg.1 hw proof h)

/-- `checkProof` returning `true` witnesses a Lean-verified `LRAT.check` proof for `cnf`. -/
theorem exists_lrat_of_checkProof (cnf : CNF Nat) (proof : ByteArray) (trim : Bool)
    (h : checkProof cnf proof trim = true) :
    ∃ steps : Array LRAT.IntAction, LRAT.check steps cnf = true := by
  unfold checkProof at h
  cases hp : LRAT.parseLRATProof proof with
  | error _ => rw [hp] at h; cases h
  | ok steps =>
    rw [hp] at h
    exact ⟨if trim then (Lean.Meta.Tactic.BVDecide.LRAT.trim steps).toOption.getD steps else steps, h⟩

/-- `checkProofWithFallback` returning `true` witnesses a Lean-verified `LRAT.check` proof for
`cnf` whether the trimmed or untrimmed replay pass accepted it. -/
theorem exists_lrat_of_checkProofWithFallback (cnf : CNF Nat) (proof : ByteArray) (trim : Bool)
    (h : checkProofWithFallback cnf proof trim = true) :
    ∃ steps : Array LRAT.IntAction, LRAT.check steps cnf = true := by
  unfold checkProofWithFallback at h
  split at h
  · rename_i h1; exact exists_lrat_of_checkProof cnf proof trim h1
  · split at h
    · exact exists_lrat_of_checkProof cnf proof false h
    · cases h

/-- End-to-end soundness of `checkProofWithFallback` on `optProg`. -/
theorem Prog.holds_of_checkProofWithFallback_opt (p : Prog) (hwf : p.wf = true)
    (proof : ByteArray) (trim : Bool)
    (h : checkProofWithFallback p.optProg.1.cnfS proof trim = true) : ∀ env, p.holds env := by
  obtain ⟨steps, hchk⟩ := exists_lrat_of_checkProofWithFallback _ proof trim h
  exact p.holds_of_check_opt hwf steps hchk

/-- End-to-end soundness of `checkProofWithFallback` on plain `p.cnf`. -/
theorem Prog.holds_of_checkProofWithFallback (p : Prog) (hwf : p.wf = true)
    (proof : ByteArray) (trim : Bool)
    (h : checkProofWithFallback p.cnf proof trim = true) : ∀ env, p.holds env := by
  obtain ⟨steps, hchk⟩ := exists_lrat_of_checkProofWithFallback _ proof trim h
  exact holds_of_check p hwf steps hchk

end AIRLean.Symb
