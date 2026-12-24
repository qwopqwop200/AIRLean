import AIRLean.Verdict.Guards
import AIRLean.Verdict.Seal
import AIRLean.Verdict.Trust
import AIRLean.Verdict.ProfileMonotone
import AIRLean.Check.Replay
import AIRLean.Check.SyncRace
import AIRLean.Prove.Sound
import AIRLean.Prove.SoundExtra
import AIRLean.Prove.EquivSound

/-!
# Top-level pipeline soundness corollaries (`Verdict/Corollaries.lean`)

CompCert `Complements.v`-style user-facing soundness corollaries composing AIRLean's
verdict guards (`Verdict/Guards`), cryptographic/session-bound decider seals (`Verdict/Seal`),
per-finding trust assumptions (`Verdict/Trust`), hardware-profile monotonicity
(`Verdict/ProfileMonotone`), Stage-B witness/synchronization replay (`Check/Replay`,
`Check/SyncRace`), and total prove-mode verification (`Prove/Sound`, `Prove/SoundExtra`,
`Prove/EquivSound`).

Headline corollaries:
* `confirmed_or_definite_has_authorized_seal`: any `CONFIRMED`/`DEFINITE` finding that passes
  both `decideTier` and `Seal.verifySeals` is never Apple code and carries a matching seal record
  from an authorized Lean decider (with a `CONFIRMED` seal whenever the finding is `CONFIRMED`).
* `violated_assumption_never_strong`: any finding with a `.violated` trust assumption is capped
  below `CONFIRMED`/`DEFINITE` by `assumptionGate` (and never strengthened in rank).
* `untested_hw_caps_measured_only`: on an untested hardware profile, `hwGate` caps measured-evidence
  `CONFIRMED`/`DEFINITE` findings to `SUSPECT` while leaving specification-only verdicts untouched.
* `proved_kernel_terminates_and_ensures`: total concurrent grid-level soundness of `airlean prove`
  (monolithic or sliced LRAT certificates), wrapping `Prove.prove_sound_terminates_grid`.
* `proved_equiv_terminates_and_agrees`: total kernel equivalence soundness of `airlean prove --equiv`
  (monolithic or sliced LRAT certificates), wrapping `Prove.proveEquiv_sound_terminates` and
  `Prove.proveEquiv_sound_sliced_terminates`.
-/

namespace AIRLean.Verdict.Corollaries

open AIRLean.Verdict
open AIRLean.Verdict.Assumptions
open AIRLean.Verdict.ProfileMonotone
open AIRLean.Prove
open AIRLean.Phases
open AIRLean.Grid
open AIRLean.Sem.Group (Loc)

/-- **Top-level seal & tier-guard soundness.** Any `CONFIRMED`/`DEFINITE` finding `f` that passes
the tier guard (`decideTier f = f.tier`) and whose report claim `c` (with `c.tier = f.tier`)
passes `Seal.verifySeals records claims = []`:
1. is never Apple code (`appleCode f = false`), and
2. carries a matching seal record `r ∈ records` from an authorized Lean decider
   `(r.decider, r.source) ∈ Seal.allowed c`, matching `kind` and strong tier rank, with
   `r.tier = Seal.CONFIRMED` whenever `c.tier = Seal.CONFIRMED`. -/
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
    unfold decideTier at hguard
    cases hv : violation f with
    | none => rfl
    | some _ =>
      rw [hv] at hguard
      dsimp only at hguard
      rcases ht with h | h <;> rw [h] at hguard <;> exact absurd hguard (by decide)
  have hnotApple : appleCode f = false := by
    cases ha : appleCode f with
    | false => rfl
    | true =>
      have hsome := violation_apple f ht ha
      rw [hviol] at hsome
      cases hsome
  have hstrong : Seal.isStrong c.tier = true := by
    rw [hct]
    rcases ht with h | h <;> simp [Seal.isStrong, Seal.CONFIRMED, Seal.DEFINITE, CONFIRMED, DEFINITE, h]
  obtain ⟨r, hr, hall, hkind, hrStrong, hrRank, _, _, _, _, _, _⟩ :=
    Seal.verifySeals_ok hseals c hc hstrong
  refine ⟨hnotApple, r, hr, hall, hkind, hrStrong, hrRank, fun hconf => ?_⟩
  rw [hconf] at hrRank
  have hc0 : Seal.tierRank Seal.CONFIRMED = 0 := by decide
  have hr0 : Seal.tierRank r.tier = 0 := by omega
  unfold Seal.tierRank at hr0
  split at hr0
  · exact beq_iff_eq.mp ‹_›
  · split at hr0 <;> omega

/-- **Top-level assumption-violation soundness.** Whenever any trust assumption in `states` is
`.violated`, `assumptionGate f states` never emits `CONFIRMED` or `DEFINITE` and never strengthens
the tier rank of `f`. -/
theorem violated_assumption_never_strong (f : Finding)
    (states : List (String × Assumptions.TriggerState)) (id : String)
    (hv : (id, .violated) ∈ states) :
    (assumptionGate f states).2 ≠ CONFIRMED ∧
    (assumptionGate f states).2 ≠ DEFINITE ∧
    rank f.tier ≤ rank (assumptionGate f states).2 := by
  have hrank := assumptionGate_rank f states
  by_cases ht : f.tier = CONFIRMED ∨ f.tier = DEFINITE
  · have hcap := assumptionGate_violated_blocks_strong f states id hv ht
    rw [hcap]
    refine ⟨by decide, by decide, ?_⟩
    rw [← hcap]; exact hrank
  · have hnc : f.tier ≠ CONFIRMED := fun h => ht (.inl h)
    have hnd : f.tier ≠ DEFINITE := fun h => ht (.inr h)
    have hft : (f.tier == CONFIRMED || f.tier == DEFINITE) = false := by
      simp [hnc, hnd]
    have hpass : assumptionGate f states = (false, f.tier) := by
      simp [assumptionGate, hft]
    rw [hpass]
    exact ⟨hnc, hnd, Nat.le_refl _⟩

/-- **Top-level untested-hardware soundness.** On an untested hardware build
(`buildTested fam mac bld chip = false`):
1. every `CONFIRMED`/`DEFINITE` finding relying on measured hardware evidence is capped to `SUSPECT`,
2. every specification-only finding (`usesMeasuredEvidence f = false`) is preserved unchanged, and
3. `hwGate` never strengthens any finding's tier rank (and is no stronger than any tested profile). -/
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

/-- **Top-level total soundness for `airlean prove` (grid-level concurrent execution).**
If `symGoal c = .ok s` and either a monolithic (`proveOKSym`) or sliced (`proveOKSliced`) LRAT
certificate verifies, then for every valid initial device memory `m0` satisfying `c.Fixed m0` and
`Requires s m0`, non-empty threadgroups `hpos`, and arbitrary per-threadgroup initial threadgroup
memories `tm0`, there exists a complete concurrent `Grid.GStep (c.gridOf M)` execution in which
every threadgroup finishes (`TGDone`), every thread terminates at `.done`, and the final device
memory satisfies `Ensures s m0` under every final threadgroup memory `tmF`. -/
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

/-- **Top-level total soundness for `airlean prove --equiv` (bit-exact kernel equivalence).**
If `symEquiv c1 c2 uncompared = .ok s` and either a monolithic (`proveEquivOKSym`) or sliced
(`proveEquivOKSliced`) LRAT certificate verifies, then for every valid pair of initial memories
`m0_1`, `m0_2` agreeing on all spec buffers and satisfying `EquivRequires c1 s m0_1`, terminating
in-bounds executions `ms1`, `ms2` exist unconditionally (with every thread halting at `.done` and
every schedule of every non-empty threadgroup step-bounded and deadlock-free) and their final
memories agree bit-for-bit on every compared spec buffer. -/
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
      EquivComparedEq c1 c2 uncompared (ms1 c1.groups.size) (ms2 c2.groups.size) := by
  rcases hok with ⟨proof, hp⟩ | ⟨proofs, hp⟩
  · exact proveEquiv_sound_terminates hs hp M m0_1 m0_2 hfix1 hfix2 hbuf hreq
  · exact proveEquiv_sound_sliced_terminates hs hp M m0_1 m0_2 hfix1 hfix2 hbuf hreq

end AIRLean.Verdict.Corollaries
