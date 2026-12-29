import AIRLean.Hazard.RenderPassCheckDefs

/-!
# Metal Render Pass & Render-Compute Hazard Checks — soundness proofs

Semantic `Prop` specification (`RenderSpecViolation`) of the four Metal API render pass
and render-to-compute rules (including transitive multi-hop fence/`MTLEvent` reachability
`SyncPath`), together with soundness (`checkRenderPasses_sound`) and
clean-when-violation-free (`checkRenderPasses_clean_of_no_violation`) theorems.
-/

namespace AIRLean.Hazard.RenderPassCheck

/-- Non-empty transitive synchronization path from encoder `e1` to encoder `e2` in command
buffer `cb` over recorded fence and `MTLEvent` edges. -/
inductive SyncPath (syncs : List SyncEdgeInfo) (cb : Nat) : Nat → Nat → Prop where
  | step {s : SyncEdgeInfo} :
      s ∈ syncs → s.cb = cb → SyncPath syncs cb s.fromEnc s.toEnc
  | trans {a b c : Nat} :
      SyncPath syncs cb a b → SyncPath syncs cb b c → SyncPath syncs cb a c

/-- Semantic Metal API violation for a memoryless attachment using Load/Store/StoreAndResolve. -/
def MemorylessViolation (passes : List RenderPassInfo) (f : RenderFinding) : Prop :=
  ∃ p ∈ passes, ∃ a ∈ p.attachments,
    a.uid ≠ 0 ∧
    a.storageMode = 3 ∧
    (a.loadAction = 1 ∨ a.storeAction = 1 ∨ a.storeAction = 3) ∧
    f.kind = "memoryless-load-store" ∧
    f.rule = "memoryless-load-store" ∧
    f.cb = p.cb ∧
    f.enc = p.enc ∧
    f.seq = none ∧
    f.resourceUid = a.uid

/-- Semantic Metal API violation for MSAA resolve attachment misconfiguration. -/
def MsaaResolveViolation (passes : List RenderPassInfo) (f : RenderFinding) : Prop :=
  ∃ p ∈ passes, ∃ a ∈ p.attachments,
    a.uid ≠ 0 ∧
    ((a.sampleCount > 1 ∧ a.resolveUid ≠ 0 ∧ a.resolveUid = a.uid ∧
        (a.storeAction = 2 ∨ a.storeAction = 3)) ∨
     ((a.storeAction = 2 ∨ a.storeAction = 3) ∧ a.resolveUid = 0) ∨
     (a.sampleCount = 1 ∧ a.resolveUid ≠ 0 ∧ (a.storeAction = 2 ∨ a.storeAction = 3))) ∧
    f.kind = "msaa-resolve-conflict" ∧
    f.rule = "msaa-resolve-conflict" ∧
    f.cb = p.cb ∧
    f.enc = p.enc ∧
    f.seq = none ∧
    f.resourceUid = a.uid

/-- Semantic subresource overlap predicate between draw `d`'s read textures and attachment `a`. -/
def DrawReadsAttachmentSpec (d : RenderDrawInfo) (a : AttachmentInfo) : Prop :=
  (d.readTexRanges ≠ [] ∧
    ∃ r ∈ d.readTexRanges,
      r.uid = a.uid ∧ r.levelLo ≤ a.level ∧ a.level < r.levelHi ∧
        r.sliceLo ≤ a.slice ∧ a.slice < r.sliceHi) ∨
  (d.readTexRanges = [] ∧ a.level = 0 ∧ a.slice = 0 ∧ a.uid ∈ d.readTexs)

/-- Semantic Metal API violation for sampling a texture subresource overlapping a writable
color attachment in a draw without a preceding intra-pass barrier covering that resource. -/
def FeedbackLoopViolation (passes : List RenderPassInfo) (f : RenderFinding) : Prop :=
  ∃ p ∈ passes, ∃ a ∈ p.attachments, ∃ d ∈ p.draws,
    a.uid ≠ 0 ∧
    colorSlotWritable d.colorWriteMask a.slot = true ∧
    DrawReadsAttachmentSpec d a ∧
    (∀ br ∈ p.barriers, br.n < d.n →
      br.scopeRenderTargets = false ∧ br.scopeTextures = false ∧ a.uid ∉ br.res) ∧
    f.kind = "render-feedback-loop" ∧
    f.rule = "render-feedback-loop" ∧
    f.cb = p.cb ∧
    f.enc = p.enc ∧
    f.seq = d.seq ∧
    f.kernel = d.kernel ∧
    f.resourceUid = a.uid

/-- Semantic Metal API violation for a later compute encoder accessing an untracked resource
stored by an earlier render pass in the same command buffer without any transitive fence/event
synchronization path `SyncPath`. -/
def RenderComputeViolation (passes : List RenderPassInfo) (computes : List ComputeTouchInfo)
    (syncs : List SyncEdgeInfo) (f : RenderFinding) : Prop :=
  ∃ p ∈ passes, ∃ a ∈ p.attachments, ∃ c ∈ computes,
    f.resourceUid ≠ 0 ∧
    p.cb = c.cb ∧
    p.n < c.n ∧
    p.enc ≠ c.enc ∧
    (((a.storeAction = 1 ∨ a.storeAction = 3) ∧ f.resourceUid = a.uid) ∨
     ((a.storeAction = 2 ∨ a.storeAction = 3) ∧ f.resourceUid = a.resolveUid)) ∧
    f.resourceUid ∈ c.res ∧
    f.resourceUid ∈ c.untrackedRes ∧
    ¬ SyncPath syncs p.cb p.enc c.enc ∧
    f.kind = "render-compute-barrier" ∧
    f.rule = "render-compute-barrier" ∧
    f.cb = c.cb ∧
    f.enc = c.enc ∧
    f.seq = c.seq ∧
    f.kernel = c.kernel

/-- Unified semantic specification: `f` witnesses one of the four Metal API render pass
or render-to-compute synchronization violations in `(passes, computes, syncs)`. -/
def RenderSpecViolation (passes : List RenderPassInfo) (computes : List ComputeTouchInfo)
    (syncs : List SyncEdgeInfo) (f : RenderFinding) : Prop :=
  MemorylessViolation passes f ∨
  MsaaResolveViolation passes f ∨
  FeedbackLoopViolation passes f ∨
  RenderComputeViolation passes computes syncs f

/-! ## Transitive Sync Reachability Equivalence -/

private theorem dedupNatsAux_mem {seen xs : List Nat} {x : Nat} :
    x ∈ dedupNatsAux seen xs ↔ x ∈ xs ∧ x ∉ seen := by
  induction xs generalizing seen with
  | nil => simp [dedupNatsAux]
  | cons u rest ih =>
    unfold dedupNatsAux
    split
    · rename_i hseen
      have huseen : u ∈ seen := List.contains_iff_mem.mp hseen
      rw [ih]
      constructor
      · rintro ⟨hr, hns⟩; exact ⟨List.mem_cons_of_mem u hr, hns⟩
      · rintro ⟨hmem, hns⟩
        rcases List.mem_cons.mp hmem with rfl | hr
        · exact False.elim (hns huseen)
        · exact ⟨hr, hns⟩
    · rename_i hnotseen
      have hunot : u ∉ seen := fun hm => hnotseen (List.contains_iff_mem.mpr hm)
      rw [List.mem_cons, ih]
      constructor
      · rintro (rfl | ⟨hr, hns⟩)
        · exact ⟨List.mem_cons_self, hunot⟩
        · exact ⟨List.mem_cons_of_mem u hr, fun hs => hns (List.mem_cons_of_mem u hs)⟩
      · rintro ⟨hmem, hns⟩
        rcases List.mem_cons.mp hmem with rfl | hr
        · exact Or.inl rfl
        · by_cases hxu : x = u
          · exact Or.inl hxu
          · exact Or.inr ⟨hr, fun hs => by
              rcases List.mem_cons.mp hs with rfl | h'
              · exact hxu rfl
              · exact hns h'⟩

private theorem dedupNatsAux_nodup : ∀ (seen xs : List Nat), (dedupNatsAux seen xs).Nodup
  | _, [] => List.nodup_nil
  | seen, u :: rest => by
    unfold dedupNatsAux
    split
    · exact dedupNatsAux_nodup seen rest
    · rw [List.nodup_cons]
      refine ⟨fun hm => ?_, dedupNatsAux_nodup (u :: seen) rest⟩
      have hns := (dedupNatsAux_mem.mp hm).2
      exact hns List.mem_cons_self

private theorem dedupNats_mem_iff {xs : List Nat} {x : Nat} :
    x ∈ dedupNats xs ↔ x ∈ xs := by
  unfold dedupNats
  rw [dedupNatsAux_mem]
  simp

private theorem dedupNats_nodup (xs : List Nat) : (dedupNats xs).Nodup :=
  dedupNatsAux_nodup [] xs

private theorem nodup_length_le_of_subset :
    ∀ (xs ys : List Nat), xs.Nodup → (∀ x ∈ xs, x ∈ ys) → xs.length ≤ ys.length
  | [], _, _, _ => Nat.zero_le _
  | x :: xs, ys, hnd, hsub => by
    have hmem : x ∈ ys := hsub x List.mem_cons_self
    have ⟨hnx, hnd'⟩ := List.nodup_cons.mp hnd
    have hsub' : ∀ y ∈ xs, y ∈ ys.erase x := fun y hy =>
      (List.mem_erase_of_ne (fun (h : y = x) => hnx (h ▸ hy))).mpr (hsub y (List.mem_cons_of_mem x hy))
    have ih := nodup_length_le_of_subset xs (ys.erase x) hnd' hsub'
    have hlen : (ys.erase x).length = ys.length - 1 := List.length_erase_of_mem hmem
    have hpos : 0 < ys.length := List.length_pos_of_mem hmem
    simp only [List.length_cons]
    omega

private def syncStepFn (cb : Nat) (acc : List Nat) (s : SyncEdgeInfo) : List Nat :=
  if s.cb == cb && acc.contains s.fromEnc && !acc.contains s.toEnc then s.toEnc :: acc else acc

private theorem syncStep_eq_foldl (syncs : List SyncEdgeInfo) (cb : Nat) (reached : List Nat) :
    syncStep syncs cb reached = syncs.foldl (syncStepFn cb) reached := rfl

private theorem syncStep_fold_subset (cb : Nat) :
    ∀ (edges : List SyncEdgeInfo) (acc : List Nat) (x : Nat),
      x ∈ acc → x ∈ edges.foldl (syncStepFn cb) acc
  | [], _, _, hx => hx
  | e :: rest, acc, x, hx => by
    apply syncStep_fold_subset cb rest
    unfold syncStepFn
    split
    · exact List.mem_cons_of_mem _ hx
    · exact hx

private theorem syncStep_fold_length_ge (cb : Nat) :
    ∀ (edges : List SyncEdgeInfo) (acc : List Nat),
      acc.length ≤ (edges.foldl (syncStepFn cb) acc).length
  | [], _ => Nat.le_refl _
  | e :: rest, acc => by
    have h1 : acc.length ≤ (syncStepFn cb acc e).length := by
      unfold syncStepFn
      split
      · exact Nat.le_succ _
      · exact Nat.le_refl _
    exact Nat.le_trans h1 (syncStep_fold_length_ge cb rest _)

private theorem syncStep_fold_eq_of_length_eq (cb : Nat) :
    ∀ (edges : List SyncEdgeInfo) (acc : List Nat),
      (edges.foldl (syncStepFn cb) acc).length = acc.length →
      edges.foldl (syncStepFn cb) acc = acc
  | [], _, _ => rfl
  | e :: rest, acc, hlen => by
    rw [List.foldl_cons] at hlen ⊢
    have hge1 : acc.length ≤ (syncStepFn cb acc e).length := by
      unfold syncStepFn; split <;> simp
    have hge2 : (syncStepFn cb acc e).length ≤ (rest.foldl (syncStepFn cb) (syncStepFn cb acc e)).length :=
      syncStep_fold_length_ge cb rest _
    have heq1 : (syncStepFn cb acc e).length = acc.length := by omega
    have hstepEq : syncStepFn cb acc e = acc := by
      unfold syncStepFn at heq1 ⊢
      split at heq1
      · simp at heq1
      · rename_i hneg
        simp only [hneg, Bool.false_eq_true, ↓reduceIte]
    rw [hstepEq] at hlen ⊢
    exact syncStep_fold_eq_of_length_eq cb rest acc hlen

private theorem syncStep_fold_nodup (cb : Nat) :
    ∀ (edges : List SyncEdgeInfo) (acc : List Nat),
      acc.Nodup → (edges.foldl (syncStepFn cb) acc).Nodup
  | [], _, hnd => hnd
  | e :: rest, acc, hnd => by
    apply syncStep_fold_nodup cb rest
    unfold syncStepFn
    split
    · rename_i hcond
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcond
      rw [List.nodup_cons]
      refine ⟨fun hm => ?_, hnd⟩
      have ht := List.contains_iff_mem.mpr hm
      rw [hcond.2] at ht
      cases ht
    · exact hnd

private theorem syncStep_fold_in_targets (cb : Nat) (U : List Nat) :
    ∀ (edges : List SyncEdgeInfo) (acc : List Nat),
      (∀ x ∈ acc, x ∈ U) →
      (∀ s ∈ edges, s.toEnc ∈ U) →
      ∀ x ∈ edges.foldl (syncStepFn cb) acc, x ∈ U
  | [], _, hacc, _, x, hx => hacc x hx
  | e :: rest, acc, hacc, hedges, x, hx => by
    apply syncStep_fold_in_targets cb U rest (syncStepFn cb acc e) _
      (fun s hs => hedges s (List.mem_cons_of_mem e hs)) x hx
    intro y hy
    unfold syncStepFn at hy
    split at hy
    · rcases List.mem_cons.mp hy with rfl | hy'
      · exact hedges e List.mem_cons_self
      · exact hacc y hy'
    · exact hacc y hy

private theorem syncStep_fold_closed (cb : Nat) :
    ∀ (edges : List SyncEdgeInfo) (acc : List Nat) (s : SyncEdgeInfo),
      s ∈ edges → s.cb = cb → s.fromEnc ∈ acc →
      s.toEnc ∈ edges.foldl (syncStepFn cb) acc
  | [], _, _, hs, _, _ => by cases hs
  | e :: rest, acc, s, hs, hcb, hfrom => by
    rcases List.mem_cons.mp hs with rfl | hs'
    · apply syncStep_fold_subset cb rest
      unfold syncStepFn
      by_cases hto : acc.contains s.toEnc = true
      · have hmem : s.toEnc ∈ acc := List.contains_iff_mem.mp hto
        split
        · exact List.mem_cons_self
        · exact hmem
      · have htoNot : s.toEnc ∉ acc := fun hm => hto (List.contains_iff_mem.mpr hm)
        have hcond : (s.cb == cb && acc.contains s.fromEnc && !acc.contains s.toEnc) = true := by
          simp [hcb, hfrom, htoNot]
        simp only [hcond, ↓reduceIte]
        exact List.mem_cons_self
    · apply syncStep_fold_closed cb rest (syncStepFn cb acc e) s hs' hcb
      unfold syncStepFn
      split
      · exact List.mem_cons_of_mem _ hfrom
      · exact hfrom

private theorem syncReachLoop_subset (syncs : List SyncEdgeInfo) (cb : Nat) :
    ∀ (fuel : Nat) (reached : List Nat) (x : Nat),
      x ∈ reached → x ∈ syncReachLoop syncs cb fuel reached
  | 0, _, _, hx => hx
  | fuel + 1, reached, x, hx => by
    unfold syncReachLoop
    dsimp only
    have h1 : x ∈ syncStep syncs cb reached := syncStep_fold_subset cb syncs reached x hx
    split
    · exact h1
    · exact syncReachLoop_subset syncs cb fuel _ x h1

private theorem syncReachLoop_closed (syncs : List SyncEdgeInfo) (cb : Nat) :
    ∀ (fuel : Nat) (reached : List Nat),
      reached.Nodup →
      (∀ x ∈ reached, x ∈ syncs.map (·.toEnc)) →
      syncs.length < reached.length + fuel →
      ∀ s ∈ syncs, s.cb = cb →
        s.fromEnc ∈ syncReachLoop syncs cb fuel reached →
        s.toEnc ∈ syncReachLoop syncs cb fuel reached
  | 0, reached, hnd, hsub, hlt => by
    have hle : reached.length ≤ (syncs.map (·.toEnc)).length :=
      nodup_length_le_of_subset reached (syncs.map (·.toEnc)) hnd hsub
    rw [List.length_map] at hle
    omega
  | fuel + 1, reached, hnd, hsub, hlt => by
    unfold syncReachLoop
    dsimp only
    split
    · rename_i hlenEq
      have hlen : (syncStep syncs cb reached).length = reached.length := beq_iff_eq.mp hlenEq
      have heq : syncStep syncs cb reached = reached :=
        syncStep_fold_eq_of_length_eq cb syncs reached hlen
      rw [heq]
      intro s hs hcb hfrom
      rw [← heq]
      exact syncStep_fold_closed cb syncs reached s hs hcb hfrom
    · rename_i hlenNe
      have hne : (syncStep syncs cb reached).length ≠ reached.length := fun h =>
        hlenNe (beq_iff_eq.mpr h)
      have hge : reached.length ≤ (syncStep syncs cb reached).length :=
        syncStep_fold_length_ge cb syncs reached
      have hlt' : syncs.length < (syncStep syncs cb reached).length + fuel := by omega
      have hnd' : (syncStep syncs cb reached).Nodup :=
        syncStep_fold_nodup cb syncs reached hnd
      have hsub' : ∀ x ∈ syncStep syncs cb reached, x ∈ syncs.map (·.toEnc) := by
        rw [syncStep_eq_foldl]
        exact syncStep_fold_in_targets cb (syncs.map (·.toEnc)) syncs reached hsub
          (fun s hs => List.mem_map_of_mem hs)
      exact syncReachLoop_closed syncs cb fuel (syncStep syncs cb reached) hnd' hsub' hlt'

private theorem syncPath_has_first_edge {syncs : List SyncEdgeInfo} {cb a b : Nat}
    (hp : SyncPath syncs cb a b) :
    ∃ s ∈ syncs, s.cb = cb ∧ s.fromEnc = a := by
  induction hp with
  | step hs hcb => exact ⟨_, hs, hcb, rfl⟩
  | trans _ _ ih1 _ => exact ih1

private theorem syncPath_mem_of_closed {syncs : List SyncEdgeInfo} {cb e1 : Nat} {S : List Nat}
    (hfirst : ∀ s ∈ syncs, s.cb = cb → s.fromEnc = e1 → s.toEnc ∈ S)
    (hclosed : ∀ s ∈ syncs, s.cb = cb → s.fromEnc ∈ S → s.toEnc ∈ S)
    {a b : Nat} (hp : SyncPath syncs cb a b) :
    (a = e1 ∨ a ∈ S) → b ∈ S := by
  induction hp with
  | step hs hcb =>
    rintro (rfl | ha)
    · exact hfirst _ hs hcb rfl
    · exact hclosed _ hs hcb ha
  | trans _ _ ih1 ih2 =>
    intro ha
    exact ih2 (Or.inr (ih1 ha))

private theorem syncStep_fold_sound (syncs : List SyncEdgeInfo) (cb e1 : Nat) :
    ∀ (edges : List SyncEdgeInfo) (acc : List Nat),
      (∀ s ∈ edges, s ∈ syncs) →
      (∀ x ∈ acc, SyncPath syncs cb e1 x) →
      ∀ x ∈ edges.foldl (syncStepFn cb) acc, SyncPath syncs cb e1 x
  | [], _, _, hacc, x, hx => hacc x hx
  | e :: rest, acc, hedges, hacc, x, hx => by
    apply syncStep_fold_sound syncs cb e1 rest (syncStepFn cb acc e)
      (fun s hs => hedges s (List.mem_cons_of_mem e hs)) _ x hx
    intro y hy
    unfold syncStepFn at hy
    split at hy
    · rename_i hcond
      simp only [Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at hcond
      rcases List.mem_cons.mp hy with rfl | hy'
      · exact SyncPath.trans (hacc e.fromEnc hcond.1.2)
          (SyncPath.step (hedges e List.mem_cons_self) hcond.1.1)
      · exact hacc y hy'
    · exact hacc y hy

private theorem syncReachLoop_sound (syncs : List SyncEdgeInfo) (cb e1 : Nat) :
    ∀ (fuel : Nat) (reached : List Nat),
      (∀ x ∈ reached, SyncPath syncs cb e1 x) →
      ∀ x ∈ syncReachLoop syncs cb fuel reached, SyncPath syncs cb e1 x
  | 0, _, hacc, x, hx => hacc x hx
  | fuel + 1, reached, hacc, x, hx => by
    unfold syncReachLoop at hx
    dsimp only at hx
    have hstep : ∀ y ∈ syncStep syncs cb reached, SyncPath syncs cb e1 y :=
      syncStep_fold_sound syncs cb e1 syncs reached (fun _ hs => hs) hacc
    split at hx
    · exact hstep x hx
    · exact syncReachLoop_sound syncs cb e1 fuel _ hstep x hx

/-- Exact equivalence between fuel-bounded `hasSyncBetween` and transitive `SyncPath`. -/
theorem hasSyncBetween_iff (syncs : List SyncEdgeInfo) (cb e1 e2 : Nat) :
    hasSyncBetween syncs cb e1 e2 = true ↔ SyncPath syncs cb e1 e2 := by
  unfold hasSyncBetween
  dsimp only
  let rawFirst := syncs.filterMap fun s =>
    if s.cb == cb && s.fromEnc == e1 then some s.toEnc else none
  let first := dedupNats rawFirst
  change (if first.isEmpty then false
          else (syncReachLoop syncs cb (syncs.length + 1) first).contains e2) = true ↔
         SyncPath syncs cb e1 e2
  have hfirstMem : ∀ x, x ∈ first ↔ ∃ s ∈ syncs, s.cb = cb ∧ s.fromEnc = e1 ∧ s.toEnc = x := by
    intro x
    rw [dedupNats_mem_iff, List.mem_filterMap]
    constructor
    · rintro ⟨s, hs, hopt⟩
      split at hopt
      · rename_i hcond
        simp only [Bool.and_eq_true, beq_iff_eq] at hcond
        exact ⟨s, hs, hcond.1, hcond.2, Option.some.inj hopt⟩
      · cases hopt
    · rintro ⟨s, hs, hcb, hfrom, rfl⟩
      refine ⟨s, hs, ?_⟩
      simp [hcb, hfrom]
  constructor
  · intro ht
    split at ht
    · cases ht
    · have hmem : e2 ∈ syncReachLoop syncs cb (syncs.length + 1) first :=
        List.contains_iff_mem.mp ht
      apply syncReachLoop_sound syncs cb e1 (syncs.length + 1) first _ e2 hmem
      intro y hy
      obtain ⟨s, hs, hcb, hfrom, rfl⟩ := (hfirstMem y).mp hy
      rw [← hfrom]
      exact SyncPath.step hs hcb
  · intro hp
    cases hempty : first.isEmpty with
    | true =>
      have hnil : first = [] := List.isEmpty_iff.mp hempty
      obtain ⟨s, hs, hcb, hfrom⟩ := syncPath_has_first_edge hp
      have hm : s.toEnc ∈ first := (hfirstMem s.toEnc).mpr ⟨s, hs, hcb, hfrom, rfl⟩
      rw [hnil] at hm
      cases hm
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hpos : 0 < first.length := by
        cases h : first with
        | nil => simp [h] at hempty
        | cons _ _ => simp
      have hlt : syncs.length < first.length + (syncs.length + 1) := by omega
      have hsub : ∀ x ∈ first, x ∈ syncs.map (·.toEnc) := by
        intro x hx
        obtain ⟨s, hs, _, _, rfl⟩ := (hfirstMem x).mp hx
        exact List.mem_map_of_mem hs
      have hclosed := syncReachLoop_closed syncs cb (syncs.length + 1) first
        (dedupNats_nodup rawFirst) hsub hlt
      have hfirstIn : ∀ s ∈ syncs, s.cb = cb → s.fromEnc = e1 →
          s.toEnc ∈ syncReachLoop syncs cb (syncs.length + 1) first := fun s hs hcb hfrom =>
        syncReachLoop_subset syncs cb (syncs.length + 1) first s.toEnc
          ((hfirstMem s.toEnc).mpr ⟨s, hs, hcb, hfrom, rfl⟩)
      exact List.contains_iff_mem.mpr (syncPath_mem_of_closed hfirstIn hclosed hp (Or.inl rfl))

private theorem no_sync_of_hasSyncBetween_false {syncs : List SyncEdgeInfo} {cb e1 e2 : Nat}
    (h : hasSyncBetween syncs cb e1 e2 = false) :
    ¬ SyncPath syncs cb e1 e2 := fun hp => by
  have ht := (hasSyncBetween_iff syncs cb e1 e2).mpr hp
  rw [h] at ht
  cases ht

/-! ## Component Soundness Lemmas -/

private theorem mem_storedAttachmentUids_iff {p : RenderPassInfo} {u : Nat} :
    u ∈ storedAttachmentUids p ↔
      ∃ a ∈ p.attachments,
        u ≠ 0 ∧
        (((a.storeAction = 1 ∨ a.storeAction = 3) ∧ u = a.uid) ∨
         ((a.storeAction = 2 ∨ a.storeAction = 3) ∧ u = a.resolveUid)) := by
  constructor
  · intro h
    rw [storedAttachmentUids, List.mem_flatMap] at h
    obtain ⟨a, ha, hu⟩ := h
    rw [attachmentStoredUids, List.mem_append] at hu
    refine ⟨a, ha, ?_⟩
    rcases hu with h1 | h2
    · split at h1
      · rename_i hcond
        simp only [List.mem_singleton] at h1
        simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at hcond
        subst h1
        exact ⟨hcond.1, Or.inl ⟨hcond.2, rfl⟩⟩
      · cases h1
    · split at h2
      · rename_i hcond
        simp only [List.mem_singleton] at h2
        simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at hcond
        subst h2
        exact ⟨hcond.1, Or.inr ⟨hcond.2, rfl⟩⟩
      · cases h2
  · rintro ⟨a, ha, hne, hst⟩
    rw [storedAttachmentUids, List.mem_flatMap]
    refine ⟨a, ha, ?_⟩
    rw [attachmentStoredUids, List.mem_append]
    rcases hst with ⟨hsa, rfl⟩ | ⟨hsa, rfl⟩
    · left
      have hcond : (a.uid != 0 && (a.storeAction == 1 || a.storeAction == 3)) = true := by
        simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq]
        exact ⟨hne, hsa⟩
      simp [hcond]
    · right
      have hcond : (a.resolveUid != 0 && (a.storeAction == 2 || a.storeAction == 3)) = true := by
        simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq]
        exact ⟨hne, hsa⟩
      simp [hcond]

private theorem checkPassMemoryless_sound {passes : List RenderPassInfo} {p : RenderPassInfo}
    {f : RenderFinding} (hp : p ∈ passes) (hf : f ∈ checkPassMemoryless p) :
    MemorylessViolation passes f := by
  rw [checkPassMemoryless, List.mem_flatMap] at hf
  obtain ⟨a, ha, hfa⟩ := hf
  split at hfa
  · rename_i hbad
    simp only [List.mem_singleton] at hfa
    subst hfa
    simp only [isMemorylessBad, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq,
      beq_iff_eq] at hbad
    refine ⟨p, hp, a, ha, hbad.1.1, hbad.1.2, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
    rcases hbad.2 with (h1 | h2) | h3
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr h3)
  · cases hfa

private theorem checkPassMsaaResolve_sound {passes : List RenderPassInfo} {p : RenderPassInfo}
    {f : RenderFinding} (hp : p ∈ passes) (hf : f ∈ checkPassMsaaResolve p) :
    MsaaResolveViolation passes f := by
  rw [checkPassMsaaResolve, List.mem_flatMap] at hf
  obtain ⟨a, ha, hfa⟩ := hf
  split at hfa
  · rename_i hbad
    simp only [List.mem_singleton] at hfa
    subst hfa
    simp only [isMsaaResolveBad, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq,
      beq_iff_eq, decide_eq_true_eq] at hbad
    refine ⟨p, hp, a, ha, hbad.1, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
    rcases hbad.2 with (⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ | ⟨h1, h2⟩) | ⟨⟨h1, h2⟩, h3⟩
    · exact Or.inl ⟨h1, h2, h3, h4⟩
    · exact Or.inr (Or.inl ⟨h1, h2⟩)
    · exact Or.inr (Or.inr ⟨h1, h2, h3⟩)
  · cases hfa

private theorem drawReadsAttachment_sound {d : RenderDrawInfo} {a : AttachmentInfo}
    (h : drawReadsAttachment d a = true) : DrawReadsAttachmentSpec d a := by
  unfold drawReadsAttachment at h
  cases hEmpty : d.readTexRanges.isEmpty with
  | false =>
    have hne : d.readTexRanges ≠ [] := by
      intro hnil
      simp [hnil] at hEmpty
    simp only [hEmpty, Bool.not_false, ↓reduceIte, List.any_eq_true, Bool.and_eq_true,
      beq_iff_eq, decide_eq_true_eq] at h
    obtain ⟨r, hr, ⟨⟨⟨⟨huid, hlo⟩, hhi⟩, hslo⟩, hshi⟩⟩ := h
    exact Or.inl ⟨hne, r, hr, huid, hlo, hhi, hslo, hshi⟩
  | true =>
    have hnil : d.readTexRanges = [] := List.isEmpty_iff.mp hEmpty
    simp only [hEmpty, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
      beq_iff_eq, List.contains_iff_mem] at h
    obtain ⟨⟨hlv, hsl⟩, hmem⟩ := h
    exact Or.inr ⟨hnil, hlv, hsl, hmem⟩

private theorem no_barrier_of_hasPassBarrierFor_false {barriers : List RenderBarrierInfo}
    {drawN uid : Nat} (h : hasPassBarrierFor barriers drawN uid = false) :
    ∀ br ∈ barriers, br.n < drawN →
      br.scopeRenderTargets = false ∧ br.scopeTextures = false ∧ uid ∉ br.res := by
  intro br hbr hlt
  have hall : (br.n < drawN && (br.scopeRenderTargets || br.scopeTextures || br.res.contains uid)) = false := by
    rw [hasPassBarrierFor, List.any_eq_false] at h
    exact Bool.eq_false_iff.mpr (h br hbr)
  have hltb : decide (br.n < drawN) = true := decide_eq_true hlt
  simp only [hltb, Bool.true_and, Bool.or_eq_false_iff] at hall
  refine ⟨hall.1.1, hall.1.2, ?_⟩
  intro hmem
  have htrue : br.res.contains uid = true := List.contains_iff_mem.mpr hmem
  rw [hall.2] at htrue
  cases htrue

private theorem checkPassFeedbackLoops_sound {passes : List RenderPassInfo} {p : RenderPassInfo}
    {f : RenderFinding} (hp : p ∈ passes) (hf : f ∈ checkPassFeedbackLoops p) :
    FeedbackLoopViolation passes f := by
  rw [checkPassFeedbackLoops, List.mem_flatMap] at hf
  obtain ⟨d, hd, hfd⟩ := hf
  rw [List.mem_flatMap] at hfd
  obtain ⟨u, _, hfu⟩ := hfd
  split at hfu
  · rename_i hfb
    simp only [List.mem_singleton] at hfu
    subst hfu
    simp only [isFeedbackLoop, Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne, ne_eq,
      List.any_eq_true, beq_iff_eq] at hfb
    obtain ⟨⟨hne, ⟨a, ha, ⟨⟨hau, hwr⟩, hread⟩⟩⟩, hnobar⟩ := hfb
    subst hau
    exact ⟨p, hp, a, ha, d, hd, hne, hwr, drawReadsAttachment_sound hread,
      no_barrier_of_hasPassBarrierFor_false hnobar,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · cases hfu

private theorem checkRenderComputeHazards_sound {passes : List RenderPassInfo}
    {computes : List ComputeTouchInfo} {syncs : List SyncEdgeInfo} {f : RenderFinding}
    (hf : f ∈ checkRenderComputeHazards passes computes syncs) :
    RenderComputeViolation passes computes syncs f := by
  rw [checkRenderComputeHazards, List.mem_flatMap] at hf
  obtain ⟨p, hp, hfp⟩ := hf
  rw [List.mem_flatMap] at hfp
  obtain ⟨c, hc, hfc⟩ := hfp
  rw [List.mem_flatMap] at hfc
  obtain ⟨u, _, hfu⟩ := hfc
  split at hfu
  · rename_i hhaz
    simp only [List.mem_singleton] at hfu
    subst hfu
    simp only [isRenderComputeHazard, Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne, ne_eq,
      beq_iff_eq, decide_eq_true_eq, List.contains_iff_mem] at hhaz
    obtain ⟨⟨⟨⟨⟨⟨⟨hne, hcb⟩, hlt⟩, henc⟩, hstored⟩, hres⟩, huntr⟩, hnosync⟩ := hhaz
    obtain ⟨a, ha, _, hst⟩ := mem_storedAttachmentUids_iff.mp hstored
    exact ⟨p, hp, a, ha, c, hc, hne, hcb, hlt, henc, hst, hres, huntr,
      no_sync_of_hasSyncBetween_false hnosync,
      rfl, rfl, rfl, rfl, rfl, rfl⟩
  · cases hfu

/-! ## Headline Theorems -/

/-- Headline soundness theorem: every finding returned by `checkRenderPasses` witnesses a
genuine Metal API render pass or render-to-compute specification violation. -/
theorem checkRenderPasses_sound
    (passes : List RenderPassInfo) (computes : List ComputeTouchInfo) (syncs : List SyncEdgeInfo)
    (f : RenderFinding) (hf : f ∈ checkRenderPasses passes computes syncs) :
    RenderSpecViolation passes computes syncs f := by
  rw [checkRenderPasses] at hf
  simp only [List.mem_append, List.mem_flatMap] at hf
  rcases hf with ((⟨p, hp, hmem⟩ | ⟨p, hp, hmsaa⟩) | ⟨p, hp, hfb⟩) | hrc
  · exact Or.inl (checkPassMemoryless_sound hp hmem)
  · exact Or.inr (Or.inl (checkPassMsaaResolve_sound hp hmsaa))
  · exact Or.inr (Or.inr (Or.inl (checkPassFeedbackLoops_sound hp hfb)))
  · exact Or.inr (Or.inr (Or.inr (checkRenderComputeHazards_sound hrc)))

/-- Headline zero-false-positive theorem: when no semantic Metal API render pass or
render-to-compute violation exists, `checkRenderPasses` emits zero findings. -/
theorem checkRenderPasses_clean_of_no_violation
    (passes : List RenderPassInfo) (computes : List ComputeTouchInfo) (syncs : List SyncEdgeInfo)
    (hnone : ∀ f, ¬ RenderSpecViolation passes computes syncs f) :
    checkRenderPasses passes computes syncs = [] := by
  cases h : checkRenderPasses passes computes syncs with
  | nil => rfl
  | cons f rest =>
    exact False.elim (hnone f (checkRenderPasses_sound passes computes syncs f (h ▸ List.mem_cons_self)))

end AIRLean.Hazard.RenderPassCheck
