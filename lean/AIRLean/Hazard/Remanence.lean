import AIRLean.Hazard.Ivs
import AIRLean.Hazard.HeapAlias
import AIRLean.Hazard.HazardRules

/-!
# Multi-Hop Cross-Dispatch Data-Remanence, Indirect-Args Unwritten-Read & Recycled-Heap Hygiene

Reuses `AIRLean.Hazard.Ivs` (canonical sorted disjoint half-open byte intervals) and
`AIRLean.Hazard.HeapAlias` (physical `MTLHeap` placement / `makeAliasable` overlap proofs) to track
physical byte-interval provenance across chained dispatches, blits, `MTLHeap` `makeAliasable`
suballocations, and GPU-written indirect dispatch argument / ICB range buffers (`size ∈ {8, 12, 24}`).

Decides `remanence_chain` and `indirect_unwritten_read`: `DEFINITE` only when an unbroken
physical-byte provenance chain leaves at least one consumed byte uninitialized or owned by a prior
aliasable allocation without an intervening write.

Headline theorems:
* `remanence_chain_sound`
* `full_overwrite_clears_remanence`
* `indirect_unwritten_sound`
-/

namespace AIRLean.Hazard.Remanence
open AIRLean.Hazard.Ivs
open AIRLean.HeapAlias
open AIRLean.HazardRules

/-! ## Interval-set helpers with kernel-checked invariants -/

/-- Clear every interval in `written` from `dirty`. -/
def clearIvs (dirty written : Ivs) : Ivs :=
  written.foldl (fun acc iv => Ivs.subtract acc iv.1 iv.2) dirty

theorem wf_clearIvs {dirty written : Ivs} (hd : WF dirty) : WF (clearIvs dirty written) := by
  unfold clearIvs
  induction written generalizing dirty with
  | nil => exact hd
  | cons iv rest ih => exact ih (wf_subtract hd iv.1 iv.2)

theorem mem_clearIvs_iff {dirty : Ivs} (hd : WF dirty) (written : Ivs) (x : Nat) :
    mem x (clearIvs dirty written) ↔ mem x dirty ∧ ¬ mem x written := by
  unfold clearIvs
  induction written generalizing dirty with
  | nil =>
    simp only [List.foldl_nil]
    constructor
    · intro h; exact ⟨h, mem_nil x⟩
    · exact And.left
  | cons iv rest ih =>
    obtain ⟨lo, hi⟩ := iv
    simp only [List.foldl_cons, mem_cons_iff]
    rw [ih (wf_subtract hd lo hi), mem_subtract_iff hd lo hi x]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      refine ⟨h1, fun h => ?_⟩
      rcases h with h | h
      · exact h2 h
      · exact h3 h
    · rintro ⟨h1, hnot⟩
      exact ⟨⟨h1, fun h => hnot (Or.inl h)⟩, fun h => hnot (Or.inr h)⟩

/-- Shift an interval set `xs` bounded within `[srcOff, srcOff + size)` into `[dstOff, dstOff + size)`
via a blit copy. -/
def shiftSlice (xs : Ivs) (srcOff dstOff size : Nat) : Ivs :=
  let sliced := Ivs.inter xs (Ivs.singleton srcOff (srcOff + size))
  sliced.foldl (fun acc iv => Ivs.insert acc (iv.1 - srcOff + dstOff) (iv.2 - srcOff + dstOff)) Ivs.empty

theorem wf_shiftSlice (xs : Ivs) (srcOff dstOff size : Nat) :
    WF (shiftSlice xs srcOff dstOff size) := by
  unfold shiftSlice
  suffices ∀ (l : Ivs) (acc : Ivs), WF acc →
      WF (l.foldl (fun a iv => Ivs.insert a (iv.1 - srcOff + dstOff) (iv.2 - srcOff + dstOff)) acc)
    from this _ Ivs.empty wf_empty
  intro l
  induction l with
  | nil => intro acc h; exact h
  | cons iv rest ih => intro acc h; exact ih _ (wf_insert h _ _)

private theorem mem_foldl_shift {l acc : Ivs} {srcOff dstOff x : Nat}
    (hb : ∀ iv ∈ l, srcOff ≤ iv.1 ∧ iv.1 < iv.2) :
    mem x (l.foldl (fun a iv => Ivs.insert a (iv.1 - srcOff + dstOff) (iv.2 - srcOff + dstOff)) acc) ↔
      mem x acc ∨ ∃ iv ∈ l, (iv.1 - srcOff + dstOff ≤ x ∧ x < iv.2 - srcOff + dstOff) := by
  induction l generalizing acc with
  | nil =>
    simp only [List.foldl_nil]
    constructor
    · exact Or.inl
    · rintro (h | ⟨_, h, _⟩)
      · exact h
      · cases h
  | cons iv rest ih =>
    have hb1 := hb iv List.mem_cons_self
    have hbr : ∀ j ∈ rest, srcOff ≤ j.1 ∧ j.1 < j.2 := fun j hj => hb j (List.mem_cons_of_mem _ hj)
    simp only [List.foldl_cons]
    rw [ih hbr, mem_insert_iff]
    constructor
    · rintro ((h | h) | ⟨j, hj, hmem⟩)
      · exact Or.inl h
      · exact Or.inr ⟨iv, List.mem_cons_self, h⟩
      · exact Or.inr ⟨j, List.mem_cons_of_mem _ hj, hmem⟩
    · rintro (h | ⟨j, hj, hmem⟩)
      · exact Or.inl (Or.inl h)
      · rcases List.mem_cons.mp hj with rfl | hj'
        · exact Or.inl (Or.inr hmem)
        · exact Or.inr ⟨j, hj', hmem⟩

private theorem iv_bounds_of_inter_singleton {xs : Ivs} (hx : WF xs) {srcOff size : Nat}
    {iv : Iv} (hiv : iv ∈ Ivs.inter xs (Ivs.singleton srcOff (srcOff + size))) :
    srcOff ≤ iv.1 ∧ iv.1 < iv.2 ∧ iv.2 ≤ srcOff + size := by
  have hwf := wf_inter hx (wf_singleton srcOff (srcOff + size))
  have hlt : iv.1 < iv.2 := by
    have : ∀ (b : Nat) (l : Ivs), WFFrom b l → ∀ j ∈ l, j.1 < j.2 := by
      intro b l hw
      induction l generalizing b with
      | nil => intro j hj; cases hj
      | cons hd tl ih =>
        intro j hj
        rcases List.mem_cons.mp hj with rfl | hj'
        · exact hw.2.1
        · exact ih _ hw.2.2 j hj'
    exact this 0 _ hwf iv hiv
  have hlo : mem iv.1 (Ivs.inter xs (Ivs.singleton srcOff (srcOff + size))) :=
    ⟨iv, hiv, Nat.le_refl _, hlt⟩
  have hhi : mem (iv.2 - 1) (Ivs.inter xs (Ivs.singleton srcOff (srcOff + size))) :=
    ⟨iv, hiv, by omega, by omega⟩
  have h1 := ((mem_inter_iff hx (wf_singleton srcOff (srcOff + size)) iv.1).mp hlo).2
  have h2 := ((mem_inter_iff hx (wf_singleton srcOff (srcOff + size)) (iv.2 - 1)).mp hhi).2
  unfold Ivs.singleton at h1 h2
  by_cases hsz : srcOff < srcOff + size
  · simp only [hsz, ite_true, mem_cons_iff] at h1 h2
    rcases h1 with ⟨h1a, h1b⟩ | hn
    · rcases h2 with ⟨h2a, h2b⟩ | hn2
      · omega
      · exact absurd hn2 (mem_nil _)
    · exact absurd hn (mem_nil _)
  · simp only [hsz, ite_false] at h1
    exact absurd h1 (mem_nil _)

theorem mem_shiftSlice_iff {xs : Ivs} (hx : WF xs) (srcOff dstOff size y : Nat) :
    mem y (shiftSlice xs srcOff dstOff size) ↔
      dstOff ≤ y ∧ y < dstOff + size ∧ mem (y - dstOff + srcOff) xs := by
  unfold shiftSlice
  dsimp only
  have hb : ∀ iv ∈ Ivs.inter xs (Ivs.singleton srcOff (srcOff + size)), srcOff ≤ iv.1 ∧ iv.1 < iv.2 := by
    intro iv hiv
    have h := iv_bounds_of_inter_singleton hx hiv
    exact ⟨h.1, h.2.1⟩
  rw [mem_foldl_shift hb]
  constructor
  · rintro (h | ⟨iv, hiv, hlo, hhi⟩)
    · exact absurd h (mem_nil y)
    · have hbd := iv_bounds_of_inter_singleton hx hiv
      have hsrc : mem (y - dstOff + srcOff) (Ivs.inter xs (Ivs.singleton srcOff (srcOff + size))) :=
        ⟨iv, hiv, by omega, by omega⟩
      have hmem := (mem_inter_iff hx (wf_singleton srcOff (srcOff + size)) (y - dstOff + srcOff)).mp hsrc
      exact ⟨by omega, by omega, hmem.1⟩
  · rintro ⟨hlo, hhi, hxs⟩
    have hsing : mem (y - dstOff + srcOff) (Ivs.singleton srcOff (srcOff + size)) := by
      unfold Ivs.singleton
      have hsz : srcOff < srcOff + size := by omega
      simp only [hsz, ite_true, mem_cons_iff]
      exact Or.inl ⟨by omega, by omega⟩
    have hin : mem (y - dstOff + srcOff) (Ivs.inter xs (Ivs.singleton srcOff (srcOff + size))) :=
      (mem_inter_iff hx (wf_singleton srcOff (srcOff + size)) _).mpr ⟨hxs, hsing⟩
    obtain ⟨iv, hiv, h1, h2⟩ := hin
    have hbd := iv_bounds_of_inter_singleton hx hiv
    exact Or.inr ⟨iv, hiv, by omega, by omega⟩

/-! ## Multi-hop provenance state & steps -/

/-- Association map from buffer `uid` to its canonical dirty/remanent byte intervals `Ivs`. -/
abbrev RemMap := List (Nat × Ivs)

/-- Lookup the dirty/remanent byte intervals of buffer `uid` (empty if absent). -/
def lookupIvs (m : RemMap) (uid : Nat) : Ivs :=
  match m.lookup uid with
  | some xs => xs
  | none => Ivs.empty

/-- Update buffer `uid`'s dirty/remanent byte intervals in `m`. -/
def setIvs (m : RemMap) (uid : Nat) (xs : Ivs) : RemMap :=
  (uid, xs) :: m.filter (fun p => p.1 != uid)

/-- Every interval set stored in `m` satisfies `Ivs.WF`. -/
def MapWF (m : RemMap) : Prop := ∀ p ∈ m, WF p.2

theorem wf_lookupIvs {m : RemMap} (hm : MapWF m) (uid : Nat) : WF (lookupIvs m uid) := by
  unfold lookupIvs
  cases hl : m.lookup uid with
  | none => exact wf_empty
  | some xs =>
    have hmem : (uid, xs) ∈ m := by
      clear hm
      induction m with
      | nil => simp [List.lookup] at hl
      | cons hd tl ih =>
        obtain ⟨k, v⟩ := hd
        rw [List.lookup_cons] at hl
        by_cases hk : uid = k
        · subst hk; simp at hl; subst hl; exact List.mem_cons_self
        · have hne : (uid == k) = false := by simp [hk]
          rw [hne] at hl
          exact List.mem_cons_of_mem _ (ih hl)
    exact hm (uid, xs) hmem

theorem lookupIvs_setIvs_same (m : RemMap) (uid : Nat) (xs : Ivs) :
    lookupIvs (setIvs m uid xs) uid = xs := by
  simp [lookupIvs, setIvs]

theorem lookupIvs_setIvs_other (m : RemMap) {u1 u2 : Nat} (hne : u1 ≠ u2) (xs : Ivs) :
    lookupIvs (setIvs m u1 xs) u2 = lookupIvs m u2 := by
  unfold lookupIvs setIvs
  rw [List.lookup_cons]
  have h1 : (u2 == u1) = false := by simp [hne.symm]
  rw [h1]
  simp only
  suffices ∀ l : RemMap, (l.filter (fun p => p.1 != u1)).lookup u2 = l.lookup u2 by rw [this]
  intro l
  induction l with
  | nil => rfl
  | cons hd tl ih =>
    obtain ⟨k, v⟩ := hd
    by_cases hk : k = u1
    · subst hk
      simp [List.filter, List.lookup_cons, h1, ih]
    · have hne' : (k != u1) = true := by simp [hk]
      simp [List.filter, hne', List.lookup_cons, ih]

theorem mapWF_setIvs {m : RemMap} (hm : MapWF m) {uid : Nat} {xs : Ivs} (hx : WF xs) :
    MapWF (setIvs m uid xs) := by
  intro p hp
  unfold setIvs at hp
  rcases List.mem_cons.mp hp with rfl | hp'
  · exact hx
  · exact hm p (List.mem_filter.mp hp').1

/-- One step in a cross-dispatch / blit / placement-heap provenance chain. -/
inductive HopStep where
  /-- A freshly allocated uninitialized buffer of `len` bytes. -/
  | allocUninit (opN uid len : Nat)
  /-- A complete exact dispatch write of intervals `written` to buffer `uid`. -/
  | dispatchWrite (opN uid : Nat) (written : Ivs)
  /-- A blit `fillBuffer` clearing `[lo, hi)` on `uid`. -/
  | blitFill (opN uid lo hi : Nat)
  /-- A blit `copyFromBuffer` propagating dirty bytes from `(srcUid, srcOff)` to `(dstUid, dstOff)`. -/
  | blitCopy (opN srcUid dstUid srcOff dstOff size : Nat)
  /-- A `MTLHeap` `makeAliasable` / placement reuse from `rPrior` to `rNew`: when exact physical
      overlap exists (`aliasOverlap rPrior rNew = some ov`, `ov.exact = true`), `[ov.offB, ov.offB + ov.span)`
      on `rNew.uid` carries remanent bytes from `rPrior`. -/
  | heapAlias (opN : Nat) (rPrior rNew : BufRange)
  deriving Repr

/-- Apply one provenance step to the dirty-byte map. -/
def evalStep (m : RemMap) : HopStep → RemMap
  | .allocUninit _ uid len =>
    setIvs m uid (Ivs.singleton 0 len)
  | .dispatchWrite _ uid written =>
    setIvs m uid (clearIvs (lookupIvs m uid) written)
  | .blitFill _ uid lo hi =>
    setIvs m uid (Ivs.subtract (lookupIvs m uid) lo hi)
  | .blitCopy _ srcUid dstUid srcOff dstOff size =>
    let srcDirty := lookupIvs m srcUid
    let dstDirty := lookupIvs m dstUid
    let cleared := Ivs.subtract dstDirty dstOff (dstOff + size)
    let copied := shiftSlice srcDirty srcOff dstOff size
    setIvs m dstUid (Ivs.union cleared copied)
  | .heapAlias _ rPrior rNew =>
    match aliasOverlap rPrior rNew with
    | some ov =>
      if ov.exact then
        let cur := lookupIvs m rNew.uid
        setIvs m rNew.uid (Ivs.insert cur ov.offB (ov.offB + ov.span))
      else m
    | none => m

theorem mapWF_evalStep {m : RemMap} (hm : MapWF m) (s : HopStep) : MapWF (evalStep m s) := by
  cases s with
  | allocUninit _ uid len =>
    exact mapWF_setIvs hm (wf_singleton 0 len)
  | dispatchWrite _ uid written =>
    exact mapWF_setIvs hm (wf_clearIvs (wf_lookupIvs hm uid))
  | blitFill _ uid lo hi =>
    exact mapWF_setIvs hm (wf_subtract (wf_lookupIvs hm uid) lo hi)
  | blitCopy _ srcUid dstUid srcOff dstOff size =>
    exact mapWF_setIvs hm (wf_union (wf_subtract (wf_lookupIvs hm dstUid) dstOff (dstOff + size)))
  | heapAlias _ rPrior rNew =>
    simp only [evalStep]
    cases hov : aliasOverlap rPrior rNew with
    | none => exact hm
    | some ov =>
      dsimp only
      split
      · exact mapWF_setIvs hm (wf_insert (wf_lookupIvs hm rNew.uid) ov.offB (ov.offB + ov.span))
      · exact hm

/-- Evaluate a multi-hop provenance chain in program order. -/
def evalChain (init : RemMap) (chain : List HopStep) : RemMap :=
  chain.foldl evalStep init

theorem mapWF_evalChain {init : RemMap} (hi : MapWF init) (chain : List HopStep) :
    MapWF (evalChain init chain) := by
  unfold evalChain
  induction chain generalizing init with
  | nil => exact hi
  | cons s rest ih => exact ih (mapWF_evalStep hi s)

/-- Soundness of exact `heapAlias` propagation: every newly introduced remanent byte in `rNew`
maps to the exact same physical address inside `rPrior` (grounded in `HeapAlias.aliasOverlap_exact_sound`). -/
theorem heapAlias_exact_physical {m : RemMap} {opN : Nat} {rPrior rNew : BufRange} {ov : AliasOverlap}
    (hov : aliasOverlap rPrior rNew = some ov) (hex : ov.exact = true) :
    ∃ b1 b2, pairBases? rPrior rNew = some (b1, b2) ∧
      ∀ k, k < ov.span →
        b1 + (ov.offA + k) = b2 + (ov.offB + k) ∧
        mem (ov.offB + k) (lookupIvs (evalStep m (.heapAlias opN rPrior rNew)) rNew.uid) := by
  obtain ⟨_, b1, b2, hpb, hphys⟩ := aliasOverlap_exact_sound hov hex
  refine ⟨b1, b2, hpb, fun k hk => ?_⟩
  refine ⟨(hphys k hk).1, ?_⟩
  simp only [evalStep, hov, hex, ite_true, lookupIvs_setIvs_same]
  exact (mem_insert_iff ..).mpr (Or.inr ⟨by omega, by omega⟩)

/-! ## Decision rules (`remanence_chain` and `indirect_unwritten_read`) -/

/-- Valid byte sizes for Metal GPU-written indirect argument buffers:
- 8 bytes: `MTLIndirectCommandBufferExecutionRange`
- 12 bytes: `MTLDispatchThreadgroupsIndirectArguments`
- 24 bytes: `MTLStageInRegionIndirectArguments` -/
def validIndirectSize (sz : Nat) : Bool :=
  sz == 8 || sz == 12 || sz == 24

/-- Decision rule for `remanence_chain`: returns `.none` when no consumed byte remains dirty,
`.definite` only when an unbroken exact chain (`exactChain = true`) with proven uninit/alias
origin (`provenOrigin = true`) leaves at least one consumed byte dirty, else `.suspect`. -/
def remanenceTier (init : RemMap) (chain : List HopStep) (consumerUid : Nat) (consumed : Ivs)
    (exactChain provenOrigin : Bool) : Tier :=
  let finalDirty := lookupIvs (evalChain init chain) consumerUid
  let rem := Ivs.inter finalDirty consumed
  if rem.isEmpty then .none
  else if exactChain && provenOrigin then .definite
  else .suspect

/-- Decision rule for `indirect_unwritten_read`: checks whether an indirect dispatch arguments or
ICB execution-range buffer `[argsOff, argsOff + argsSize)` (`argsSize ∈ {8, 12, 24}`) still has
at least one unwritten/remanent byte when consumed by an indirect launch. -/
def indirectUnwrittenTier (init : RemMap) (chain : List HopStep) (argsUid argsOff argsSize : Nat)
    (exactChain : Bool) : Tier :=
  if !validIndirectSize argsSize then .none
  else
    let finalDirty := lookupIvs (evalChain init chain) argsUid
    let consumed := Ivs.singleton argsOff (argsOff + argsSize)
    let rem := Ivs.inter finalDirty consumed
    if rem.isEmpty then .none
    else if exactChain then .definite
    else .suspect

/-! ## Headline soundness theorems -/

private theorem nonempty_ivs_has_mem {xs : Ivs} (hw : WF xs) (hne : xs.isEmpty = false) :
    ∃ x, mem x xs := by
  cases xs with
  | nil => simp at hne
  | cons iv rest =>
    obtain ⟨lo, hi⟩ := iv
    exact ⟨lo, (mem_cons_iff ..).mpr (Or.inl ⟨Nat.le_refl _, hw.2.1⟩)⟩

/-- **Soundness of `remanence_chain` (`DEFINITE`)**: a `DEFINITE` remanence finding guarantees
an exact provenance chain with proven uninit/alias origin and at least one concrete byte offset `b`
in the consumer's read range that remains uninitialized or remanent after evaluating the entire
multi-hop chain. -/
theorem remanence_chain_sound {init : RemMap} (hi : MapWF init) {chain : List HopStep}
    {consumerUid : Nat} {consumed : Ivs} (hc : WF consumed) {exactChain provenOrigin : Bool}
    (h : remanenceTier init chain consumerUid consumed exactChain provenOrigin = .definite) :
    exactChain = true ∧ provenOrigin = true ∧
      ∃ b, mem b consumed ∧ mem b (lookupIvs (evalChain init chain) consumerUid) := by
  unfold remanenceTier at h
  dsimp only at h
  split at h
  · cases h
  · rename_i hne
    have hne' : (Ivs.inter (lookupIvs (evalChain init chain) consumerUid) consumed).isEmpty = false := by
      cases he : (Ivs.inter (lookupIvs (evalChain init chain) consumerUid) consumed).isEmpty
      · rfl
      · exact absurd he hne
    split at h
    · rename_i hcond
      simp only [Bool.and_eq_true] at hcond
      have hfd : WF (lookupIvs (evalChain init chain) consumerUid) :=
        wf_lookupIvs (mapWF_evalChain hi chain) consumerUid
      have hinterWF : WF (Ivs.inter (lookupIvs (evalChain init chain) consumerUid) consumed) :=
        wf_inter hfd hc
      obtain ⟨b, hb⟩ := nonempty_ivs_has_mem hinterWF hne'
      have hmem := (mem_inter_iff hfd hc b).mp hb
      exact ⟨hcond.1, hcond.2, b, hmem.2, hmem.1⟩
    · cases h

private theorem inter_empty_of_disjoint {xs ys : Ivs} (hx : WF xs) (hy : WF ys)
    (hdisj : ∀ b, mem b xs → ¬ mem b ys) :
    (Ivs.inter xs ys).isEmpty = true := by
  cases h : (Ivs.inter xs ys).isEmpty
  · obtain ⟨b, hb⟩ := nonempty_ivs_has_mem (wf_inter hx hy) h
    have hm := (mem_inter_iff hx hy b).mp hb
    exact absurd hm.2 (hdisj b hm.1)
  · rfl

/-- **Full overwrite clears remanence (zero-FP)**: appending a complete `dispatchWrite` (or `blitFill`)
that covers every byte of `consumed` clears all remanence on `consumerUid`, forcing
`remanenceTier = .none`. -/
theorem full_overwrite_clears_remanence {init : RemMap} (hi : MapWF init) (chain : List HopStep)
    (opN consumerUid : Nat) (written consumed : Ivs) (hc : WF consumed)
    (hcov : ∀ b, mem b consumed → mem b written) (exactChain provenOrigin : Bool) :
    remanenceTier init (chain ++ [.dispatchWrite opN consumerUid written]) consumerUid consumed
      exactChain provenOrigin = .none := by
  unfold remanenceTier evalChain
  rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
  simp only [evalStep, lookupIvs_setIvs_same]
  have hfd : WF (lookupIvs (evalChain init chain) consumerUid) :=
    wf_lookupIvs (mapWF_evalChain hi chain) consumerUid
  have hclWF : WF (clearIvs (lookupIvs (evalChain init chain) consumerUid) written) :=
    wf_clearIvs hfd
  have hemp : (Ivs.inter (clearIvs (lookupIvs (evalChain init chain) consumerUid) written) consumed).isEmpty = true := by
    apply inter_empty_of_disjoint hclWF hc
    intro b hb hbc
    have hnot := ((mem_clearIvs_iff hfd written b).mp hb).2
    exact hnot (hcov b hbc)
  change (if (Ivs.inter (clearIvs (lookupIvs (evalChain init chain) consumerUid) written) consumed).isEmpty
    then Tier.none else if exactChain && provenOrigin then Tier.definite else Tier.suspect) = Tier.none
  rw [hemp]
  rfl

/-- Full `blitFill` covering `[lo, hi) ⊇ consumed` also clears all remanence (zero-FP). -/
theorem full_blitFill_clears_remanence {init : RemMap} (hi : MapWF init) (chain : List HopStep)
    (opN consumerUid lo hi_ : Nat) (consumed : Ivs) (hc : WF consumed)
    (hcov : ∀ b, mem b consumed → lo ≤ b ∧ b < hi_) (exactChain provenOrigin : Bool) :
    remanenceTier init (chain ++ [.blitFill opN consumerUid lo hi_]) consumerUid consumed
      exactChain provenOrigin = .none := by
  unfold remanenceTier evalChain
  rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
  simp only [evalStep, lookupIvs_setIvs_same]
  have hfd : WF (lookupIvs (evalChain init chain) consumerUid) :=
    wf_lookupIvs (mapWF_evalChain hi chain) consumerUid
  have hsubWF : WF (Ivs.subtract (lookupIvs (evalChain init chain) consumerUid) lo hi_) :=
    wf_subtract hfd lo hi_
  have hemp : (Ivs.inter (Ivs.subtract (lookupIvs (evalChain init chain) consumerUid) lo hi_) consumed).isEmpty = true := by
    apply inter_empty_of_disjoint hsubWF hc
    intro b hb hbc
    have hnot := ((mem_subtract_iff hfd lo hi_ b).mp hb).2
    exact hnot (hcov b hbc)
  change (if (Ivs.inter (Ivs.subtract (lookupIvs (evalChain init chain) consumerUid) lo hi_) consumed).isEmpty
    then Tier.none else if exactChain && provenOrigin then Tier.definite else Tier.suspect) = Tier.none
  rw [hemp]
  rfl

/-- **Soundness of `indirect_unwritten_read` (`DEFINITE`)**: a `DEFINITE` indirect-args unwritten
read guarantees a valid Metal indirect argument buffer size (`8`, `12`, or `24` bytes), an exact
provenance chain, and at least one concrete byte `b ∈ [argsOff, argsOff + argsSize)` that remains
unwritten/remanent when consumed by the indirect dispatch. -/
theorem indirect_unwritten_sound {init : RemMap} (hi : MapWF init) {chain : List HopStep}
    {argsUid argsOff argsSize : Nat} {exactChain : Bool}
    (h : indirectUnwrittenTier init chain argsUid argsOff argsSize exactChain = .definite) :
    (argsSize = 8 ∨ argsSize = 12 ∨ argsSize = 24) ∧ exactChain = true ∧
      ∃ b, argsOff ≤ b ∧ b < argsOff + argsSize ∧
        mem b (lookupIvs (evalChain init chain) argsUid) := by
  unfold indirectUnwrittenTier at h
  split at h
  · cases h
  · rename_i hval
    have hval' : validIndirectSize argsSize = true := by
      cases hv : validIndirectSize argsSize
      · simp [hv] at hval
      · rfl
    have hsz : argsSize = 8 ∨ argsSize = 12 ∨ argsSize = 24 := by
      unfold validIndirectSize at hval'
      simp only [Bool.or_eq_true, beq_iff_eq] at hval'
      rcases hval' with (h1 | h2) | h3
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr h3)
    dsimp only at h
    split at h
    · cases h
    · rename_i hne
      have hne' : (Ivs.inter (lookupIvs (evalChain init chain) argsUid)
          (Ivs.singleton argsOff (argsOff + argsSize))).isEmpty = false := by
        cases he : (Ivs.inter (lookupIvs (evalChain init chain) argsUid)
            (Ivs.singleton argsOff (argsOff + argsSize))).isEmpty
        · rfl
        · exact absurd he hne
      split at h
      · rename_i hex
        have hfd : WF (lookupIvs (evalChain init chain) argsUid) :=
          wf_lookupIvs (mapWF_evalChain hi chain) argsUid
        have hsing : WF (Ivs.singleton argsOff (argsOff + argsSize)) :=
          wf_singleton argsOff (argsOff + argsSize)
        obtain ⟨b, hb⟩ := nonempty_ivs_has_mem (wf_inter hfd hsing) hne'
        have hm := (mem_inter_iff hfd hsing b).mp hb
        have hlt : argsOff < argsOff + argsSize := by rcases hsz with rfl | rfl | rfl <;> omega
        have hbd : argsOff ≤ b ∧ b < argsOff + argsSize := by
          have hs := hm.2
          unfold Ivs.singleton at hs
          simp only [hlt, ite_true, mem_cons_iff] at hs
          rcases hs with h1 | h2
          · exact h1
          · exact absurd h2 (mem_nil b)
        exact ⟨hsz, hex, b, hbd.1, hbd.2, hm.1⟩
      · cases h

end AIRLean.Hazard.Remanence
