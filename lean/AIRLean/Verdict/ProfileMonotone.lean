import AIRLean.Verdict.HwProfiles
import AIRLean.Verdict.Guards

/-! # Hardware-profile monotonicity and evidence-tier soundness (`Verdict/ProfileMonotone.lean`) -/

namespace AIRLean.Verdict.ProfileMonotone
open AIRLean.Verdict

def ProfileLe (p₁ p₂ : HardwareProfile) : Prop :=
  (∀ r, r ∈ p₁.verifiedRules → r ∈ p₂.verifiedRules) ∧
  (∀ s, s ∈ p₁.verifiedSources → s ∈ p₂.verifiedSources) ∧
  (p₁.allowsMeasuredTags = true → p₂.allowsMeasuredTags = true) ∧
  p₂.tgMemoryWorks ≤ p₁.tgMemoryWorks

theorem ProfileLe.refl (p : HardwareProfile) : ProfileLe p p :=
  ⟨fun _ h => h, fun _ h => h, id, Int.le_refl _⟩

theorem ProfileLe.trans {p₁ p₂ p₃ : HardwareProfile} (h12 : ProfileLe p₁ p₂) (h23 : ProfileLe p₂ p₃) :
    ProfileLe p₁ p₃ :=
  ⟨fun r hr => h23.1 r (h12.1 r hr), fun s hs => h23.2.1 s (h12.2.1 s hs),
   fun ht => h23.2.2.1 (h12.2.2.1 ht), Int.le_trans h23.2.2.2 h12.2.2.2⟩

theorem profile_supports_monotone {p₁ p₂ : HardwareProfile} (hle : ProfileLe p₁ p₂) (f : Finding)
    (hs : p₁.supports f = true) : p₂.supports f = true := by
  have hmem : ∀ {b : Bool} {s : String} {xs ys : List String}, (∀ x, x ∈ xs → x ∈ ys) →
      (b || xs.contains s) = true → (b || ys.contains s) = true := fun hsub h => by
    simp only [Bool.or_eq_true, List.contains_iff_mem] at h ⊢; exact h.imp id (hsub _)
  unfold HardwareProfile.supports at hs ⊢; simp only [Bool.and_eq_true] at hs ⊢
  rcases hs with ⟨⟨⟨hrule, hsrc⟩, htag⟩, htg⟩
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · cases h : f.d "rule" <;> simp only [h] at hrule ⊢; exact hmem hle.1 hrule
  · cases h : f.d "source" <;> simp only [h] at hsrc ⊢; exact hmem hle.2.1 hsrc
  · simp only [Bool.or_eq_true] at htag ⊢; exact htag.imp id hle.2.2.1
  · cases h : f.d "rule" <;> simp only [h] at htg ⊢
    split at htg; · cases hs1 : strictNatOr0 (f.d "static") <;> cases hs2 : strictNatOr0 (f.d "dynamic") <;>
      simp only [hs1, hs2, decide_eq_true_eq] at htg ⊢; have := hle.2.2.2; omega
    · rfl

private theorem rank_le_capStrong (t : String) :
    rank t ≤ rank (if t = CONFIRMED ∨ t = DEFINITE then (true, SUSPECT) else (false, t)).2 := by
  split; · rcases ‹_› with rfl | rfl <;> decide
  · exact Nat.le_refl _

theorem profile_monotone {p₁ p₂ : HardwareProfile} (hle : ProfileLe p₁ p₂) (f : Finding) :
    rank (hwGateWith f (some p₂)).2 ≤ rank (hwGateWith f (some p₁)).2 := by
  unfold hwGateWith; dsimp only
  cases h1 : p₁.supports f
  · cases h2 : p₂.supports f; · exact Nat.le_refl _
    · simpa [h1, h2] using rank_le_capStrong f.tier
  · simp [h1, profile_supports_monotone hle f h1]

theorem untested_profile_caps_measured (f : Finding) (hm : usesMeasuredEvidence f = true)
    (ht : f.tier = CONFIRMED ∨ f.tier = DEFINITE) : (hwGateWith f none).2 = SUSPECT := by
  rcases ht with h | h <;> simp [hwGateWith, hm, h]

theorem untested_le_any_profile (p : HardwareProfile) (f : Finding) :
    rank (hwGateWith f (some p)).2 ≤ rank (hwGateWith f none).2 := by
  unfold hwGateWith; dsimp only
  cases hm : usesMeasuredEvidence f
  · simp [hm, HardwareProfile.supports_unmeasured p f hm]
  · cases hs : p.supports f; · simp [hm, hs]
    · simpa [hm, hs] using rank_le_capStrong f.tier

theorem empty_profile_rejects_measured (p : HardwareProfile)
    (hr : p.verifiedRules = []) (hs : p.verifiedSources = []) (ht : p.allowsMeasuredTags = false)
    (f : Finding) (hm : usesMeasuredEvidence f = true) : p.supports f = false := by
  unfold usesMeasuredEvidence usesMeasuredRule usesMeasuredSource at hm; unfold HardwareProfile.supports
  simp only [hr, hs, ht, List.contains_nil, Bool.or_false]; simp only [Bool.or_eq_true] at hm
  rcases hm with hrule | ((hsrc | hmt) | hmtab)
  · cases h : f.d "rule" <;> simp_all [List.contains_iff_mem]
  · cases h : f.d "source" <;> simp_all [List.contains_iff_mem]
  · simp [hmt]
  · simp [hmtab]

theorem empty_profile_caps_measured (p : HardwareProfile)
    (hr : p.verifiedRules = []) (hs : p.verifiedSources = []) (ht : p.allowsMeasuredTags = false)
    (f : Finding) (hm : usesMeasuredEvidence f = true) (htier : f.tier = CONFIRMED ∨ f.tier = DEFINITE) :
    (hwGateWith f (some p)).2 = SUSPECT := by
  have hsup := empty_profile_rejects_measured p hr hs ht f hm
  rcases htier with h | h <;> simp [hwGateWith, hsup, h]

abbrev ProfileWellFormed (p : HardwareProfile) : Prop :=
  (∀ r ∈ p.verifiedRules, r ∈ measuredRules) ∧ (∀ s ∈ p.verifiedSources, s ∈ measuredSources) ∧
  ((p.naxCoopTensorLayoutVerified = true ∨ p.naxConv2dLayoutVerified = true) → p.tensorNax = true) ∧
  p.tgMemoryApiLimit ≤ p.tgMemoryWorks ∧ 0 < p.simdWidth ∧ 0 < p.maxThreads

theorem testedProfiles_wellFormed : ∀ p ∈ testedProfiles, ProfileWellFormed p := by decide

theorem verified_nax_layout_implies_tensorNax :
    ∀ p ∈ testedProfiles,
      (p.naxCoopTensorLayoutVerified = true ∨ p.naxConv2dLayoutVerified = true) → p.tensorNax = true :=
  testedProfiles_nax_layouts_require_nax

end AIRLean.Verdict.ProfileMonotone
