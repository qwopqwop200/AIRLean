import AIRLean.Hazard.RemanenceDefs
import AIRLean.Hazard.Ivs

/-!
# Multi-Hop Cross-Dispatch Data-Remanence, Indirect-Args Unwritten-Read & Recycled-Heap Hygiene

Kernel-checked soundness proofs for `AIRLean.Hazard.Remanence`:
* `remanence_chain_sound`
* `full_overwrite_clears_remanence`
* `full_blitFill_clears_remanence`
* `indirect_unwritten_sound`
-/

namespace AIRLean.Hazard.Remanence
open AIRLean.Hazard.Ivs
open AIRLean.HeapAlias
open AIRLean.HazardRules

/-! ## Interval-set helpers with kernel-checked invariants -/

theorem wf_clearIvs {dirty written : Ivs} (hd : WF dirty) : WF (clearIvs dirty written) := by
  unfold clearIvs
  induction written generalizing dirty with
  | nil => exact hd
  | cons iv _ ih => exact ih (wf_subtract hd iv.1 iv.2)

theorem mem_clearIvs_iff {dirty : Ivs} (hd : WF dirty) (written : Ivs) (x : Nat) :
    mem x (clearIvs dirty written) ↔ mem x dirty ∧ ¬ mem x written := by
  unfold clearIvs
  induction written generalizing dirty with
  | nil => simp only [List.foldl_nil]; have := mem_nil x; grind
  | cons iv rest ih =>
    obtain ⟨lo, hi⟩ := iv
    simp only [List.foldl_cons, mem_cons_iff]
    rw [ih (wf_subtract hd lo hi), mem_subtract_iff hd lo hi x]; grind

theorem wf_shiftSlice (xs : Ivs) (srcOff dstOff size : Nat) :
    WF (shiftSlice xs srcOff dstOff size) := by
  unfold shiftSlice; dsimp only
  suffices ∀ (l acc : Ivs), WF acc →
      WF (l.foldl (fun a iv => Ivs.insert a (iv.1 - srcOff + dstOff) (iv.2 - srcOff + dstOff)) acc)
    from this _ Ivs.empty wf_empty
  intro l; induction l with
  | nil => exact fun _ h => h
  | cons _ _ ih => exact fun _ h => ih _ (wf_insert h _ _)

private theorem mem_foldl_shift {l acc : Ivs} {srcOff dstOff x : Nat}
    (hb : ∀ iv ∈ l, srcOff ≤ iv.1 ∧ iv.1 < iv.2) :
    mem x (l.foldl (fun a iv => Ivs.insert a (iv.1 - srcOff + dstOff) (iv.2 - srcOff + dstOff)) acc) ↔
      mem x acc ∨ ∃ iv ∈ l, (iv.1 - srcOff + dstOff ≤ x ∧ x < iv.2 - srcOff + dstOff) := by
  induction l generalizing acc with
  | nil => simp
  | cons iv rest ih =>
    simp only [List.foldl_cons, List.mem_cons]
    rw [ih fun j hj => hb j (List.mem_cons_of_mem _ hj), mem_insert_iff]; grind

private theorem iv_bounds_of_inter_singleton {xs : Ivs} (hx : WF xs) {srcOff size : Nat}
    {iv : Iv} (hiv : iv ∈ Ivs.inter xs (Ivs.singleton srcOff (srcOff + size))) :
    srcOff ≤ iv.1 ∧ iv.1 < iv.2 ∧ iv.2 ≤ srcOff + size := by
  have hlt := (wfFrom_lt_of_mem (wf_inter hx (wf_singleton srcOff (srcOff + size))) hiv).2
  have h1 := (mem_singleton_iff ..).mp
    ((mem_inter_iff hx (wf_singleton srcOff (srcOff + size)) iv.1).mp ⟨iv, hiv, Nat.le_refl _, hlt⟩).2
  have h2 := (mem_singleton_iff ..).mp
    ((mem_inter_iff hx (wf_singleton srcOff (srcOff + size)) (iv.2 - 1)).mp ⟨iv, hiv, by omega, by omega⟩).2
  omega

theorem mem_shiftSlice_iff {xs : Ivs} (hx : WF xs) (srcOff dstOff size y : Nat) :
    mem y (shiftSlice xs srcOff dstOff size) ↔
      dstOff ≤ y ∧ y < dstOff + size ∧ mem (y - dstOff + srcOff) xs := by
  unfold shiftSlice; dsimp only
  rw [mem_foldl_shift fun iv hiv => ⟨(iv_bounds_of_inter_singleton hx hiv).1, (iv_bounds_of_inter_singleton hx hiv).2.1⟩]
  constructor
  · rintro (h | ⟨iv, hiv, hlo, hhi⟩)
    · exact absurd h (mem_nil y)
    · have hbd := iv_bounds_of_inter_singleton hx hiv
      have hmem := (mem_inter_iff hx (wf_singleton srcOff (srcOff + size)) (y - dstOff + srcOff)).mp
        ⟨iv, hiv, by omega, by omega⟩
      exact ⟨by omega, by omega, hmem.1⟩
  · rintro ⟨hlo, hhi, hxs⟩
    obtain ⟨iv, hiv, h1, h2⟩ := (mem_inter_iff hx (wf_singleton srcOff (srcOff + size)) _).mpr
      ⟨hxs, (mem_singleton_iff ..).mpr ⟨by omega, by omega⟩⟩
    have hbd := iv_bounds_of_inter_singleton hx hiv
    exact Or.inr ⟨iv, hiv, by omega, by omega⟩

/-! ## Multi-hop provenance state & steps -/

theorem wf_lookupIvs {m : RemMap} (hm : MapWF m) (uid : Nat) : WF (lookupIvs m uid) := by
  unfold lookupIvs
  cases hl : m.lookup uid with
  | none => exact wf_empty
  | some xs =>
    obtain ⟨l₁, l₂, rfl, _⟩ := List.lookup_eq_some_iff.mp hl
    exact hm (uid, xs) (by simp)

theorem lookupIvs_setIvs_same (m : RemMap) (uid : Nat) (xs : Ivs) :
    lookupIvs (setIvs m uid xs) uid = xs := by simp [lookupIvs, setIvs]

theorem lookupIvs_setIvs_other (m : RemMap) {u1 u2 : Nat} (hne : u1 ≠ u2) (xs : Ivs) :
    lookupIvs (setIvs m u1 xs) u2 = lookupIvs m u2 := by
  have hfilt : ∀ l : RemMap, (l.filter (fun p => p.1 != u1)).lookup u2 = l.lookup u2 := by
    intro l; induction l with
    | nil => rfl
    | cons hd tl ih =>
      obtain ⟨k, v⟩ := hd
      by_cases hk : k = u1
      · simp [hk, List.lookup_cons, beq_eq_false_iff_ne.mpr hne.symm, ih]
      · simp [hk, List.lookup_cons, ih]
  simp [lookupIvs, setIvs, List.lookup_cons, beq_eq_false_iff_ne.mpr hne.symm, hfilt]

theorem mapWF_setIvs {m : RemMap} (hm : MapWF m) {uid : Nat} {xs : Ivs} (hx : WF xs) :
    MapWF (setIvs m uid xs) := fun p hp => by
  rcases List.mem_cons.mp hp with rfl | hp'
  · exact hx
  · exact hm p (List.mem_filter.mp hp').1

theorem mapWF_evalStep {m : RemMap} (hm : MapWF m) (s : HopStep) : MapWF (evalStep m s) := by
  cases s with
  | allocUninit _ _ len => exact mapWF_setIvs hm (wf_singleton 0 len)
  | dispatchWrite _ uid _ => exact mapWF_setIvs hm (wf_clearIvs (wf_lookupIvs hm uid))
  | blitFill _ uid lo hi => exact mapWF_setIvs hm (wf_subtract (wf_lookupIvs hm uid) lo hi)
  | blitCopy _ _ dstUid _ dstOff size =>
    exact mapWF_setIvs hm (wf_union (wf_subtract (wf_lookupIvs hm dstUid) dstOff (dstOff + size)))
  | heapAlias _ rPrior rNew =>
    simp only [evalStep]
    cases aliasOverlap rPrior rNew with
    | none => exact hm
    | some ov =>
      dsimp only; split
      · exact mapWF_setIvs hm (wf_insert (wf_lookupIvs hm rNew.uid) ov.offB (ov.offB + ov.span))
      · exact hm

theorem mapWF_evalChain {init : RemMap} (hi : MapWF init) (chain : List HopStep) :
    MapWF (evalChain init chain) := by
  unfold evalChain
  induction chain generalizing init with
  | nil => exact hi
  | cons s _ ih => exact ih (mapWF_evalStep hi s)

/-- Soundness of exact `heapAlias` propagation. -/
theorem heapAlias_exact_physical {m : RemMap} {opN : Nat} {rPrior rNew : BufRange} {ov : AliasOverlap}
    (hov : aliasOverlap rPrior rNew = some ov) (hex : ov.exact = true) :
    ∃ b1 b2, pairBases? rPrior rNew = some (b1, b2) ∧
      ∀ k, k < ov.span →
        b1 + (ov.offA + k) = b2 + (ov.offB + k) ∧
        mem (ov.offB + k) (lookupIvs (evalStep m (.heapAlias opN rPrior rNew)) rNew.uid) := by
  obtain ⟨_, b1, b2, hpb, hphys⟩ := aliasOverlap_exact_sound hov hex
  refine ⟨b1, b2, hpb, fun k hk => ⟨(hphys k hk).1, ?_⟩⟩
  simp only [evalStep, hov, hex, ite_true, lookupIvs_setIvs_same]
  exact (mem_insert_iff ..).mpr (Or.inr ⟨by omega, by omega⟩)

/-! ## Headline soundness theorems -/

private theorem nonempty_ivs_has_mem {xs : Ivs} (hw : WF xs) (hne : xs.isEmpty = false) :
    ∃ x, mem x xs := by
  cases xs with
  | nil => simp at hne
  | cons iv _ => exact ⟨iv.1, (mem_cons_iff ..).mpr (Or.inl ⟨Nat.le_refl _, hw.2.1⟩)⟩

/-- **Soundness of `remanence_chain` (`DEFINITE`)**. -/
theorem remanence_chain_sound {init : RemMap} (hi : MapWF init) {chain : List HopStep}
    {consumerUid : Nat} {consumed : Ivs} (hc : WF consumed) {exactChain provenOrigin : Bool}
    (h : remanenceTier init chain consumerUid consumed exactChain provenOrigin = .definite) :
    exactChain = true ∧ provenOrigin = true ∧
      ∃ b, mem b consumed ∧ mem b (lookupIvs (evalChain init chain) consumerUid) := by
  have ⟨hne, hex, hpr⟩ :
      (Ivs.inter (lookupIvs (evalChain init chain) consumerUid) consumed).isEmpty = false ∧
      exactChain = true ∧ provenOrigin = true := by
    unfold remanenceTier at h; grind
  have hfd := wf_lookupIvs (mapWF_evalChain hi chain) consumerUid
  obtain ⟨b, hb⟩ := nonempty_ivs_has_mem (wf_inter hfd hc) hne
  have hm := (mem_inter_iff hfd hc b).mp hb
  exact ⟨hex, hpr, b, hm.2, hm.1⟩

private theorem step_clears_remanence {init : RemMap} (hi : MapWF init) (chain : List HopStep)
    (step : HopStep) (consumerUid : Nat) (consumed : Ivs) (hc : WF consumed)
    (hdisj : ∀ b, mem b (lookupIvs (evalStep (evalChain init chain) step) consumerUid) → ¬ mem b consumed)
    (exactChain provenOrigin : Bool) :
    remanenceTier init (chain ++ [step]) consumerUid consumed exactChain provenOrigin = .none := by
  have hwf := wf_lookupIvs (mapWF_evalStep (mapWF_evalChain hi chain) step) consumerUid
  have hemp : (Ivs.inter (lookupIvs (evalStep (evalChain init chain) step) consumerUid) consumed).isEmpty = true := by
    cases h : (Ivs.inter _ consumed).isEmpty
    · obtain ⟨b, hb⟩ := nonempty_ivs_has_mem (wf_inter hwf hc) h
      have hm := (mem_inter_iff hwf hc b).mp hb
      exact absurd hm.2 (hdisj b hm.1)
    · rfl
  unfold remanenceTier evalChain
  simp only [List.foldl_append, List.foldl_cons, List.foldl_nil]
  change (if (Ivs.inter (lookupIvs (evalStep (evalChain init chain) step) consumerUid) consumed).isEmpty
    then Tier.none else if exactChain && provenOrigin then Tier.definite else Tier.suspect) = Tier.none
  simp [hemp]

/-- **Full overwrite clears remanence (zero-FP)**. -/
theorem full_overwrite_clears_remanence {init : RemMap} (hi : MapWF init) (chain : List HopStep)
    (opN consumerUid : Nat) (written consumed : Ivs) (hc : WF consumed)
    (hcov : ∀ b, mem b consumed → mem b written) (exactChain provenOrigin : Bool) :
    remanenceTier init (chain ++ [.dispatchWrite opN consumerUid written]) consumerUid consumed
      exactChain provenOrigin = .none :=
  step_clears_remanence hi chain _ consumerUid consumed hc (fun b hb hbc => by
    simp only [evalStep, lookupIvs_setIvs_same] at hb
    exact ((mem_clearIvs_iff (wf_lookupIvs (mapWF_evalChain hi chain) consumerUid) written b).mp hb).2 (hcov b hbc))
    exactChain provenOrigin

/-- Full `blitFill` covering `[lo, hi) ⊇ consumed` also clears all remanence (zero-FP). -/
theorem full_blitFill_clears_remanence {init : RemMap} (hi : MapWF init) (chain : List HopStep)
    (opN consumerUid lo hi_ : Nat) (consumed : Ivs) (hc : WF consumed)
    (hcov : ∀ b, mem b consumed → lo ≤ b ∧ b < hi_) (exactChain provenOrigin : Bool) :
    remanenceTier init (chain ++ [.blitFill opN consumerUid lo hi_]) consumerUid consumed
      exactChain provenOrigin = .none :=
  step_clears_remanence hi chain _ consumerUid consumed hc (fun b hb hbc => by
    simp only [evalStep, lookupIvs_setIvs_same] at hb
    exact ((mem_subtract_iff (wf_lookupIvs (mapWF_evalChain hi chain) consumerUid) lo hi_ b).mp hb).2 (hcov b hbc))
    exactChain provenOrigin

/-- **Soundness of `indirect_unwritten_read` (`DEFINITE`)**. -/
theorem indirect_unwritten_sound {init : RemMap} (hi : MapWF init) {chain : List HopStep}
    {argsUid argsOff argsSize : Nat} {exactChain : Bool}
    (h : indirectUnwrittenTier init chain argsUid argsOff argsSize exactChain = .definite) :
    (argsSize = 8 ∨ argsSize = 12 ∨ argsSize = 24) ∧ exactChain = true ∧
      ∃ b, argsOff ≤ b ∧ b < argsOff + argsSize ∧
        mem b (lookupIvs (evalChain init chain) argsUid) := by
  have ⟨hval, hrem⟩ : validIndirectSize argsSize = true ∧
      remanenceTier init chain argsUid (Ivs.singleton argsOff (argsOff + argsSize)) exactChain true = .definite := by
    unfold indirectUnwrittenTier at h; unfold remanenceTier; grind
  obtain ⟨hex, _, b, hbm, hbd⟩ := remanence_chain_sound hi (wf_singleton argsOff (argsOff + argsSize)) hrem
  have ⟨hlo, hhi⟩ := (mem_singleton_iff ..).mp hbm
  exact ⟨by unfold validIndirectSize at hval; grind, hex, b, hlo, hhi, hbd⟩

end AIRLean.Hazard.Remanence
