import AIRLean.Verdict.Guards
import AIRLean.Verdict.Seal
import AIRLean.Verdict.ProfileMonotone

/-! # Top-level pipeline soundness corollaries (`Verdict/Corollaries.lean`) -/

namespace AIRLean.Verdict.Corollaries

open AIRLean.Verdict AIRLean.Verdict.Assumptions AIRLean.Verdict.ProfileMonotone

/-- Top-level seal & tier-guard soundness. -/
theorem confirmed_or_definite_has_authorized_seal
    {f : Finding} {c : Seal.Claim} {records : List Seal.Record} {claims : List Seal.Claim}
    (ht : f.tier = CONFIRMED ∨ f.tier = DEFINITE)
    (hguard : decideTier f = f.tier)
    (hct : c.tier = f.tier)
    (hck : c.kind = f.kind)
    (hckern : c.kernel = f.kernel)
    (hcsrc : source f = .str c.source)
    (hc : c ∈ claims)
    (hseals : Seal.verifySeals records claims = []) :
    appleCode f = false ∧
    (∃ g, ((rules.find? fun p => p.1 == c.source).map Prod.snd) = some g ∧ g f = none) ∧
    ∃ r ∈ records,
      (r.decider, r.source) ∈ Seal.allowed c ∧
      r.kind = f.kind ∧
      ((r.kernel = "" ∧ Seal.kernelOptional c.source = true) ∨ (r.kernel ≠ "" ∧ r.kernel = f.kernel)) ∧
      ((r.line = none ∧ Seal.lineRequired r.decider r.source = false) ∨ (r.line.isSome = true ∧ r.line = c.line)) ∧
      ((r.rule = "" ∧ Seal.ruleRequired r.decider r.source = false) ∨ (r.rule ≠ "" ∧ r.rule = c.rule)) ∧
      Seal.observedMatches r c = true ∧
      (c.nonce.isSome = true → r.nonce = c.nonce) ∧
      (c.dispatchKey.isSome = true → r.dispatchKey = c.dispatchKey) ∧
      Seal.isStrong r.tier = true ∧
      Seal.tierRank r.tier ≤ Seal.tierRank f.tier ∧
      (f.tier = Seal.CONFIRMED → r.tier = Seal.CONFIRMED) := by
  have hviol : violation f = none := by
    unfold decideTier at hguard; split at hguard
    · assumption
    · rcases ht with h | h <;> simp [h, CONFIRMED, DEFINITE, SUSPECT] at hguard
  obtain ⟨hnotApple, s, g, hs, hg, hpass⟩ := violation_none_implies_rule_pass f ht hviol
  rw [hcsrc] at hs; injection hs with hs'; subst hs'
  have hstrong : Seal.isStrong c.tier = true := by
    rcases ht with h | h <;> simp [hct, h, Seal.isStrong, Seal.CONFIRMED, Seal.DEFINITE, CONFIRMED, DEFINITE]
  obtain ⟨r, hr, hall, hkind, hrStrong, hrRank, hkern, hline, hrule, hobs, hnonce, hdk⟩ :=
    Seal.verifySeals_ok hseals c hc hstrong
  exact ⟨hnotApple, ⟨g, hg, hpass⟩, r, hr, hall, hkind.trans hck,
    hkern.imp id (fun ⟨hne, heq⟩ => ⟨hne, heq.trans hckern⟩),
    hline, hrule, hobs, hnonce, hdk,
    hrStrong, hct ▸ hrRank, fun hconf => by
    have hcc : c.tier = Seal.CONFIRMED := hct.trans hconf
    simp only [hcc, Seal.tierRank] at hrRank; grind⟩

/-- Top-level assumption-violation soundness. -/
theorem violated_assumption_never_strong (f : Finding)
    (states : List (String × Assumptions.TriggerState)) (id : String)
    (hv : (id, .violated) ∈ states) :
    (assumptionGate f states).2 ≠ CONFIRMED ∧
    (assumptionGate f states).2 ≠ DEFINITE ∧
    rank f.tier ≤ rank (assumptionGate f states).2 := by
  refine ⟨?_, ?_, assumptionGate_rank f states⟩ <;> (
    by_cases ht : f.tier = CONFIRMED ∨ f.tier = DEFINITE
    · simp [assumptionGate_violated_blocks_strong f states id hv ht, SUSPECT, CONFIRMED, DEFINITE]
    · simp_all [assumptionGate])

/-- Top-level untested-hardware soundness. -/
theorem untested_hw_caps_measured_only (f : Finding) (fam mac bld chip : String)
    (hu : buildTested fam mac bld chip = false) :
    (usesMeasuredEvidence f = true → (f.tier = CONFIRMED ∨ f.tier = DEFINITE) →
      hwGate f fam mac bld chip = (true, SUSPECT)) ∧
    (usesMeasuredEvidence f = false →
      hwGate f fam mac bld chip = (false, f.tier)) ∧
    rank f.tier ≤ rank (hwGate f fam mac bld chip).2 :=
  ⟨fun hm ht => hwGate_untested_measured_evidence f fam mac bld chip hu hm ht,
   fun hm => hwGate_unmeasured f fam mac bld chip hm,
   hwGate_rank f fam mac bld chip⟩

end AIRLean.Verdict.Corollaries
