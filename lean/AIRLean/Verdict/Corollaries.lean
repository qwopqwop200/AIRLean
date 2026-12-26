import AIRLean.Verdict.Guards
import AIRLean.Verdict.Seal
import AIRLean.Verdict.ProfileMonotone
import AIRLean.Prove.SoundExtra
import AIRLean.Prove.EquivSound

/-! # Top-level pipeline soundness corollaries (`Verdict/Corollaries.lean`) -/

namespace AIRLean.Verdict.Corollaries

open AIRLean.Verdict AIRLean.Verdict.Assumptions AIRLean.Verdict.ProfileMonotone
open AIRLean.Prove AIRLean.Phases AIRLean.Grid
open AIRLean.Sem.Group (Loc)

/-- Top-level seal & tier-guard soundness. -/
theorem confirmed_or_definite_has_authorized_seal
    {f : Finding} {c : Seal.Claim} {records : List Seal.Record} {claims : List Seal.Claim}
    (ht : f.tier = CONFIRMED ∨ f.tier = DEFINITE)
    (hguard : decideTier f = f.tier)
    (hct : c.tier = f.tier)
    (hc : c ∈ claims)
    (hseals : Seal.verifySeals records claims = []) :
    appleCode f = false ∧
    ∃ r ∈ records,
      (r.decider, r.source) ∈ Seal.allowed c ∧
      r.kind = c.kind ∧
      Seal.isStrong r.tier = true ∧
      Seal.tierRank r.tier ≤ Seal.tierRank c.tier ∧
      (c.tier = Seal.CONFIRMED → r.tier = Seal.CONFIRMED) := by
  have hviol : violation f = none := by
    unfold decideTier at hguard; split at hguard
    · assumption
    · rcases ht with h | h <;> simp [h, CONFIRMED, DEFINITE, SUSPECT] at hguard
  have hnotApple : appleCode f = false := by
    cases ha : appleCode f
    · rfl
    · exact absurd (violation_apple f ht ha) (by simp [hviol])
  have hstrong : Seal.isStrong c.tier = true := by
    rcases ht with h | h <;> simp [hct, h, Seal.isStrong, Seal.CONFIRMED, Seal.DEFINITE, CONFIRMED, DEFINITE]
  obtain ⟨r, hr, hall, hkind, hrStrong, hrRank, _, _, _, _, _, _⟩ := Seal.verifySeals_ok hseals c hc hstrong
  exact ⟨hnotApple, r, hr, hall, hkind, hrStrong, hrRank, fun hconf => by
    simp only [hconf, Seal.tierRank] at hrRank; grind⟩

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

/-- Top-level total soundness for `airlean prove` (grid-level concurrent execution). -/
theorem proved_kernel_terminates_and_ensures {c : Ctx} {s : Sym}
    (hs : symGoal c = .ok s)
    (hok : (∃ proof, proveOKSym s proof = true) ∨ (∃ proofs, proveOKSliced s proofs = true))
    (M : Type) [Inhabited M] (m0 : Loc → UInt8) (hfix : c.Fixed m0) (hreq : Requires s m0)
    (hpos : ∀ g < c.groups.size, 0 < groupSize c.groups[g]!)
    (tm0 : Nat → TgLoc c.isTg → UInt8) :
    ∃ d, Star (Grid.GStep (c.gridOf M))
        (fun g => (c.start M g, tm0 g), fun a => m0 a.1) d ∧
      (∀ g < c.groups.size, TGDone (liftKernel c.isTg (c.kernelOf M g)) (d.1 g)) ∧
      (∀ g < c.groups.size, ∀ j < groupSize c.groups[g]!,
        ∃ th', (d.1 g).1 j = ⟨.done th', 0, #[]⟩) ∧
      ∀ tmF : TgLoc c.isTg → UInt8, Ensures s m0 (remerge c.isTg tmF d.2) :=
  prove_sound_terminates_grid hs hok M m0 hfix hreq hpos tm0

/-- Top-level total soundness for `airlean prove --equiv` (bit-exact kernel equivalence). -/
theorem proved_equiv_terminates_and_agrees {c1 c2 : Ctx} {uncompared : List String} {s : EquivSym}
    (hs : symEquiv c1 c2 uncompared = .ok s)
    (hok : (∃ proof, proveEquivOKSym s proof = true) ∨ (∃ proofs, proveEquivOKSliced s proofs = true))
    (M : Type) [Inhabited M] (m0_1 m0_2 : Loc → UInt8)
    (hfix1 : c1.Fixed m0_1) (hfix2 : c2.Fixed m0_2)
    (hbuf : EquivBufAgree c1 c2 m0_1 m0_2)
    (hreq : EquivRequires c1 s m0_1) :
    ∃ ms1 ms2 : Nat → Loc → UInt8,
      ms1 0 = m0_1 ∧ ms2 0 = m0_2 ∧
      (∀ g < c1.groups.size,
        ∃ fin, fin.2 = ms1 (g + 1) ∧
          RunIn (InB { sizes := c1.sizes, cap := c1.cap }) (c1.kernelOf M g) (c1.start M g)
            (ms1 g) fin ∧
          Star (PStep (c1.kernelOf M g)) (c1.start M g, ms1 g) fin ∧
          (∀ j < groupSize c1.groups[g]!, ∃ th, fin.1 j = ⟨.done th, 0, #[]⟩) ∧
          (0 < groupSize c1.groups[g]! →
            ∃ B : Nat,
              (∀ k d, StarN (PStep (c1.kernelOf M g)) k (c1.start M g, ms1 g) d → k ≤ B) ∧
              (∀ d, Star (PStep (c1.kernelOf M g)) (c1.start M g, ms1 g) d →
                ∃ m ≤ B, StarN (PStep (c1.kernelOf M g)) m d fin))) ∧
      (∀ g < c2.groups.size,
        ∃ fin, fin.2 = ms2 (g + 1) ∧
          RunIn (InB { sizes := c2.sizes, cap := c2.cap }) (c2.kernelOf M g) (c2.start M g)
            (ms2 g) fin ∧
          Star (PStep (c2.kernelOf M g)) (c2.start M g, ms2 g) fin ∧
          (∀ j < groupSize c2.groups[g]!, ∃ th, fin.1 j = ⟨.done th, 0, #[]⟩) ∧
          (0 < groupSize c2.groups[g]! →
            ∃ B : Nat,
              (∀ k d, StarN (PStep (c2.kernelOf M g)) k (c2.start M g, ms2 g) d → k ≤ B) ∧
              (∀ d, Star (PStep (c2.kernelOf M g)) (c2.start M g, ms2 g) d →
                ∃ m ≤ B, StarN (PStep (c2.kernelOf M g)) m d fin))) ∧
      EquivComparedEq c1 c2 uncompared (ms1 c1.groups.size) (ms2 c2.groups.size) :=
  hok.elim (fun ⟨_, hp⟩ => proveEquiv_sound_terminates hs hp M m0_1 m0_2 hfix1 hfix2 hbuf hreq)
           (fun ⟨_, hp⟩ => proveEquiv_sound_sliced_terminates hs hp M m0_1 m0_2 hfix1 hfix2 hbuf hreq)

end AIRLean.Verdict.Corollaries
