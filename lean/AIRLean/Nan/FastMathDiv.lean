import AIRLean.Nan.FastMathDivDefs

/-!
# Differential Fast-Math vs Safe/IEEE Transcendental & Domain Divergence Decider

Soundness proofs for `classifyFastMathDiv` and `decideFastMathDiv`:
`identical_outputs_never_flagged`, `fastMathDiv_definite_sound`, `tainted_or_nondet_never_definite`.
-/

namespace AIRLean.Nan.FastMathDiv

theorem identical_outputs_never_flagged {obs : FastMathObs}
    (heq : obs.safeLane = obs.fastLane) :
    classifyFastMathDiv obs = .none ∧ decideFastMathDiv obs = (.clean, .none) := by
  simp [classifyFastMathDiv, decideFastMathDiv, heq]

def DivKindSemantics (obs : FastMathObs) : DivKind → Prop
  | .none => True
  | .finiteVsNan =>
    (obs.safeLane.cls = .nan ∧ clsIsFinite obs.fastLane.cls = true) ∨
    (obs.fastLane.cls = .nan ∧ clsIsFinite obs.safeLane.cls = true)
  | .finiteVsInf =>
    (obs.safeLane.cls = .inf ∧ clsIsFinite obs.fastLane.cls = true) ∨
    (obs.fastLane.cls = .inf ∧ clsIsFinite obs.safeLane.cls = true)
  | .nanVsInf =>
    (obs.safeLane.cls = .nan ∧ obs.fastLane.cls = .inf) ∨
    (obs.fastLane.cls = .nan ∧ obs.safeLane.cls = .inf)
  | .signFlip =>
    obs.safeLane.neg ≠ obs.fastLane.neg ∧
    ((obs.safeLane.cls = .inf ∧ obs.fastLane.cls = .inf) ∨
     (obs.safeLane.cls = .fin ∧ obs.fastLane.cls = .fin))
  | .ulpGapExceeded =>
    clsIsFinite obs.safeLane.cls = true ∧
    clsIsFinite obs.fastLane.cls = true ∧
    ∃ sv fv, obs.safeLane.val = some sv ∧ obs.fastLane.val = some fv ∧
      (obs.maxUlp : Rat) * ulpSpacing obs.format sv < (fv - sv).abs

private theorem classifyFastMathDiv_sem {obs : FastMathObs} {kind : DivKind}
    (h : classifyFastMathDiv obs = kind) (hne : kind ≠ .none) :
    obs.safeLane ≠ obs.fastLane ∧ DivKindSemantics obs kind := by
  unfold classifyFastMathDiv at h; dsimp only at h
  by_cases hsame : (obs.safeLane == obs.fastLane) = true
  · simp [hsame] at h; exact absurd h.symm hne
  · have hneq : obs.safeLane ≠ obs.fastLane := fun e => hsame (beq_iff_eq.mpr e)
    simp only [hsame, Bool.false_eq_true, ↓reduceIte] at h
    split at h
    · subst h; simp_all [DivKindSemantics]
    · split at h
      · subst h; simp_all [DivKindSemantics]
      · split at h
        · subst h; simp_all [DivKindSemantics]
        · split at h
          · rename_i hc; subst h
            simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hc
            exact ⟨hneq, hc.elim (fun ⟨⟨h1, h2⟩, hs⟩ => ⟨hs, .inl ⟨h1, h2⟩⟩) (fun ⟨⟨h1, h2⟩, hs⟩ => ⟨hs, .inr ⟨h1, h2⟩⟩)⟩
          · split at h
            · rename_i hfin; simp only [Bool.and_eq_true] at hfin
              cases hs : obs.safeLane.val with
              | none => simp [hs] at h; exact absurd h.symm hne
              | some sv =>
                cases hf : obs.fastLane.val with
                | none => simp [hs, hf] at h; exact absurd h.symm hne
                | some fv =>
                  simp only [hs, hf] at h; split at h
                  · rename_i hgap; subst h; exact ⟨hneq, hfin.1, hfin.2, sv, fv, hs, hf, decide_eq_true_eq.mp hgap⟩
                  · exact absurd h.symm hne
            · exact absurd h.symm hne

theorem fastMathDiv_definite_sound {obs : FastMathObs} {kind : DivKind}
    (h : decideFastMathDiv obs = (.definite, kind)) :
    kind ≠ .none ∧
    obs.safeLane ≠ obs.fastLane ∧
    obs.inputsFinite = true ∧
    obs.taintFree = true ∧
    obs.safeDeterministic = true ∧
    obs.fastDeterministic = true ∧
    2 ≤ obs.safeReps ∧
    2 ≤ obs.fastReps ∧
    DivKindSemantics obs kind := by
  simp only [decideFastMathDiv] at h
  split at h
  · simp at h
  · rename_i hnotnone; split at h
    · rename_i hguards; simp only [Prod.mk.injEq] at h; rcases h with ⟨_, rfl⟩
      have hne : classifyFastMathDiv obs ≠ .none := fun e => hnotnone (beq_iff_eq.mpr e)
      have ⟨hlane, hsem⟩ := classifyFastMathDiv_sem rfl hne
      simp only [guardsHold, Bool.and_eq_true, decide_eq_true_eq] at hguards
      rcases hguards with ⟨⟨⟨⟨⟨hf, ht⟩, hsd⟩, hfd⟩, hsr⟩, hfr⟩
      exact ⟨hne, hlane, hf, ht, hsd, hfd, hsr, hfr, hsem⟩
    · simp at h

theorem tainted_or_nondet_never_definite {obs : FastMathObs}
    (hbad : obs.inputsFinite = false ∨ obs.taintFree = false ∨
            obs.safeDeterministic = false ∨ obs.fastDeterministic = false ∨
            obs.safeReps < 2 ∨ obs.fastReps < 2) :
    (decideFastMathDiv obs).1 ≠ .definite := by
  rcases h : decideFastMathDiv obs with ⟨t, k⟩
  intro hdef; simp only [h] at hdef; subst hdef
  have hs := fastMathDiv_definite_sound h
  rcases hbad with h1 | h2 | h3 | h4 | h5 | h6 <;> simp_all <;> omega

end AIRLean.Nan.FastMathDiv
