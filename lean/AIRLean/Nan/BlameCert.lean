/-!
# Counterfactual 1-Minimal FP16/BF16 Promotion Auto-Blame Certificate (`Nan/BlameCert.lean`)

Verifies 1-minimal counterfactual precision-promotion blame certificates (`checkBlameCert`,
`checkBlameCertWithOracle`) and proves sufficiency, 1-minimality, non-emptiness, and equivalence.
-/

namespace AIRLean.Nan.BlameCert

abbrev SiteId := Nat

def removeSite (l : SiteId) (s : List SiteId) : List SiteId := s.filter (· != l)

def nodupB : List SiteId → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && nodupB xs

theorem nodupB_iff_nodup : ∀ s : List SiteId, nodupB s = true ↔ s.Nodup
  | [] => by simp [nodupB]
  | x :: xs => by
    simp [nodupB, List.nodup_cons, nodupB_iff_nodup xs, List.contains_iff_mem]

def IsMinimalBlame (errOf : List SiteId → Rat) (tol : Rat) (S : List SiteId) : Prop :=
  S.Nodup ∧ errOf S ≤ tol ∧ ∀ l ∈ S, tol < errOf (removeSite l S)

structure BlameCert where
  tol : Rat
  baseErr : Rat
  blameSet : List SiteId
  promotedErr : Rat
  dropEvals : List (SiteId × Rat)
  deriving BEq, DecidableEq, Repr, Inhabited

def checkBlameCert (c : BlameCert) : Bool :=
  nodupB c.blameSet && decide (c.promotedErr ≤ c.tol) &&
  c.blameSet.all fun l => match c.dropEvals.lookup l with | some e => decide (c.tol < e) | none => false

def checkBlameCertWithOracle (errOf : List SiteId → Rat) (tol : Rat) (S : List SiteId) : Bool :=
  nodupB S && decide (errOf S ≤ tol) && S.all fun l => decide (tol < errOf (removeSite l S))

def CertMatchesOracle (errOf : List SiteId → Rat) (c : BlameCert) : Prop :=
  c.baseErr = errOf [] ∧ c.promotedErr = errOf c.blameSet ∧
  ∀ l ∈ c.blameSet, c.dropEvals.lookup l = some (errOf (removeSite l c.blameSet))

theorem blameCert_sufficient {c : BlameCert} (h : checkBlameCert c = true) :
    c.promotedErr ≤ c.tol ∧
    ∀ errOf : List SiteId → Rat, CertMatchesOracle errOf c → errOf c.blameSet ≤ c.tol := by
  simp only [checkBlameCert, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.2, fun _ hm => hm.2.1 ▸ h.1.2⟩

theorem blameCert_minimal_necessary {c : BlameCert} (h : checkBlameCert c = true) :
    c.blameSet.Nodup ∧
    (∀ l ∈ c.blameSet, ∃ e, c.dropEvals.lookup l = some e ∧ c.tol < e) ∧
    (∀ errOf : List SiteId → Rat, CertMatchesOracle errOf c →
      IsMinimalBlame errOf c.tol c.blameSet) := by
  simp only [checkBlameCert, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  rcases h with ⟨⟨hnodup, hsuff⟩, hdrop⟩
  have hnd := (nodupB_iff_nodup c.blameSet).mp hnodup
  have hnecc : ∀ l ∈ c.blameSet, ∃ e, c.dropEvals.lookup l = some e ∧ c.tol < e := fun l hl => by
    have hd := hdrop l hl; cases hlu : c.dropEvals.lookup l <;> simp_all
  refine ⟨hnd, hnecc, fun errOf hm => ⟨hnd, hm.2.1 ▸ hsuff, fun l hl => ?_⟩⟩
  obtain ⟨e, hlu, hgt⟩ := hnecc l hl
  rw [hm.2.2 l hl] at hlu; cases hlu; exact hgt

theorem blameCert_nonempty_of_failing {errOf : List SiteId → Rat} {c : BlameCert}
    (h : checkBlameCert c = true) (hm : CertMatchesOracle errOf c) (hfail : c.tol < errOf []) :
    c.blameSet ≠ [] ∧ 0 < c.blameSet.length := by
  have hsuff := (blameCert_sufficient h).2 errOf hm
  have hne : c.blameSet ≠ [] := fun hemp => by rw [hemp] at hsuff; grind
  exact ⟨hne, List.length_pos_iff.mpr hne⟩

theorem checkBlameCertWithOracle_iff_isMinimalBlame (errOf : List SiteId → Rat)
    (tol : Rat) (S : List SiteId) :
    checkBlameCertWithOracle errOf tol S = true ↔ IsMinimalBlame errOf tol S := by
  simp [checkBlameCertWithOracle, IsMinimalBlame, nodupB_iff_nodup, and_assoc]

theorem blameCert_no_redundant_site {errOf : List SiteId → Rat} {c : BlameCert}
    (h : checkBlameCert c = true) (hm : CertMatchesOracle errOf c)
    {l : SiteId} (hl : l ∈ c.blameSet) :
    ¬ (errOf (removeSite l c.blameSet) ≤ c.tol) := by
  have := ((blameCert_minimal_necessary h).2.2 errOf hm).2.2 l hl; grind

end AIRLean.Nan.BlameCert
