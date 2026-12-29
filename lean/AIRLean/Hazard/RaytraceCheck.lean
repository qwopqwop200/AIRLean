import AIRLean.Hazard.RaytraceCheckDefs

/-!
# Soundness proofs for `AIRLean.Hazard.RaytraceCheck`

Kernel-checked semantic characterization (`RtSpecViolation`, including transitive cross-encoder
fence/`MTLEvent` reachability `RtSyncPath` and buffer-scoped intra-encoder barriers) and soundness
theorems (`checkRaytrace_sound` and `checkRaytrace_clean_of_no_violation`) for the deterministic
Metal raytracing hazard checker defined in `AIRLean.Hazard.RaytraceCheckDefs`.
-/

namespace AIRLean.Hazard.RaytraceCheck

/-- Two byte ranges `[o1, o1 + l1)` and `[o2, o2 + l2)` share at least one concrete byte offset. -/
def BytesOverlap (o1 l1 o2 l2 : Nat) : Prop :=
  ∃ byte : Nat, o1 ≤ byte ∧ byte < o1 + l1 ∧ o2 ≤ byte ∧ byte < o2 + l2

/-- Non-empty transitive synchronization path across distinct encoders in command buffer `cb`
over recorded fence and `MTLEvent` edges. -/
inductive RtSyncPath (syncs : List RtSyncEdge) (cb : Nat) : Nat → Nat → Prop where
  | step {s : RtSyncEdge} :
      s ∈ syncs → s.cb = cb → s.fromEnc ≠ s.toEnc → RtSyncPath syncs cb s.fromEnc s.toEnc
  | trans {a b c : Nat} :
      RtSyncPath syncs cb a b → RtSyncPath syncs cb b c → RtSyncPath syncs cb a c

/-- Synchronization ordering encoder `e1` (at op `n1`) before encoder `e2` (at op `n2`) in
command buffer `cb`:
- same encoder (`e1 = e2`): a buffer-scoped intra-encoder barrier strictly between `n1` and `n2`;
- different encoders (`e1 ≠ e2`): a transitive cross-encoder fence/`MTLEvent` path `RtSyncPath`. -/
def Synced (syncs : List RtSyncEdge) (cb e1 e2 n1 n2 : Nat) : Prop :=
  (e1 = e2 ∧ ∃ s ∈ syncs, s.cb = cb ∧ s.fromEnc = e1 ∧ s.toEnc = e1 ∧
    s.scopeBuffers = true ∧ n1 < s.n ∧ s.n < n2) ∨
  (e1 ≠ e2 ∧ RtSyncPath syncs cb e1 e2)

/-- Semantic specification of a scratch-buffer overlap race finding. -/
def ScratchRaceSpec (ops : List AccelOpInfo) (syncs : List RtSyncEdge) (f : RtFinding) : Prop :=
  ∃ a ∈ ops, ∃ b ∈ ops,
    a.cb = b.cb ∧
    a.n < b.n ∧
    a.scratchUid ≠ 0 ∧
    a.scratchUid = b.scratchUid ∧
    (a.scratchUntracked = true ∨ b.scratchUntracked = true) ∧
    BytesOverlap a.scratchOff a.scratchLen b.scratchOff b.scratchLen ∧
    ¬ Synced syncs a.cb a.enc b.enc a.n b.n ∧
    f.kind = "rt-scratch-race" ∧
    f.rule = "rt-scratch-race" ∧
    f.cb = b.cb ∧
    f.enc = b.enc ∧
    f.opN = b.n ∧
    f.otherN = a.n ∧
    f.resourceUid = b.scratchUid

/-- Semantic specification of an unsynchronized cross-encoder BLAS-to-TLAS or copy/compact
hazard finding. -/
def BlasTlasHazardSpec (ops : List AccelOpInfo) (syncs : List RtSyncEdge) (f : RtFinding) : Prop :=
  ∃ blas ∈ ops, ∃ tlas ∈ ops,
    blas.cb = tlas.cb ∧
    blas.n < tlas.n ∧
    blas.accelUid ≠ 0 ∧
    (blas.accelUid ∈ tlas.refUids ∨ tlas.srcUid = blas.accelUid) ∧
    blas.accelUntracked = true ∧
    blas.enc ≠ tlas.enc ∧
    ¬ Synced syncs blas.cb blas.enc tlas.enc blas.n tlas.n ∧
    f.kind = "rt-blas-tlas-hazard" ∧
    f.rule = "rt-blas-tlas-hazard" ∧
    f.cb = tlas.cb ∧
    f.enc = tlas.enc ∧
    f.opN = tlas.n ∧
    f.otherN = blas.n ∧
    f.resourceUid = blas.accelUid

/-- Semantic specification of an unsynchronized cross-encoder accel-op-to-dispatch hazard finding. -/
def BlasDispatchHazardSpec (ops : List AccelOpInfo) (reads : List RtDispatchRead)
    (syncs : List RtSyncEdge) (f : RtFinding) : Prop :=
  ∃ op ∈ ops, ∃ d ∈ reads,
    op.cb = d.cb ∧
    op.n < d.n ∧
    op.accelUid ≠ 0 ∧
    op.accelUid ∈ d.accelUids ∧
    (op.accelUntracked = true ∨ op.accelUid ∈ d.untrackedUids) ∧
    op.enc ≠ d.enc ∧
    ¬ Synced syncs op.cb op.enc d.enc op.n d.n ∧
    f.kind = "rt-blas-tlas-hazard" ∧
    f.rule = "rt-blas-tlas-hazard" ∧
    f.cb = d.cb ∧
    f.enc = d.enc ∧
    f.opN = d.n ∧
    f.otherN = op.n ∧
    f.seq = d.seq ∧
    f.kernel = d.kernel ∧
    f.resourceUid = op.accelUid

/-- Semantic specification of an out-of-bounds intersection function table slot finding. -/
def IftSlotOobSpec (ifts : List IftInfo) (iftAccs : List IftAccessInfo) (f : RtFinding) : Prop :=
  ∃ acc ∈ iftAccs, ∃ t ∈ ifts,
    acc.iftUid ≠ 0 ∧
    t.uid = acc.iftUid ∧
    t.capacity ≤ acc.slot ∧
    f.kind = "rt-ift-slot-oob" ∧
    f.rule = "rt-ift-slot-oob" ∧
    f.cb = acc.cb ∧
    f.enc = acc.enc ∧
    f.opN = acc.n ∧
    f.seq = acc.seq ∧
    f.kernel = acc.kernel ∧
    f.resourceUid = acc.iftUid

/-- Combined semantic raytracing specification violation predicate. -/
def RtSpecViolation (ops : List AccelOpInfo) (reads : List RtDispatchRead)
    (ifts : List IftInfo) (iftAccs : List IftAccessInfo) (syncs : List RtSyncEdge)
    (f : RtFinding) : Prop :=
  ScratchRaceSpec ops syncs f ∨
  BlasTlasHazardSpec ops syncs f ∨
  BlasDispatchHazardSpec ops reads syncs f ∨
  IftSlotOobSpec ifts iftAccs f

/-! ## Range Overlap & Transitive Sync Equivalences -/

theorem rangesOverlap_iff (o1 l1 o2 l2 : Nat) :
    rangesOverlap o1 l1 o2 l2 = true ↔ BytesOverlap o1 l1 o2 l2 := by
  unfold rangesOverlap BytesOverlap
  constructor
  · intro h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨hl1, hl2⟩, h1⟩, h2⟩ := h
    exact ⟨max o1 o2, by omega, by omega, by omega, by omega⟩
  · rintro ⟨byte, h1, h2, h3, h4⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    omega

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

private def rtSyncStepFn (cb : Nat) (acc : List Nat) (s : RtSyncEdge) : List Nat :=
  if s.cb == cb && s.fromEnc != s.toEnc && acc.contains s.fromEnc && !acc.contains s.toEnc then
    s.toEnc :: acc
  else acc

private theorem rtSyncStep_eq_foldl (syncs : List RtSyncEdge) (cb : Nat) (reached : List Nat) :
    rtSyncStep syncs cb reached = syncs.foldl (rtSyncStepFn cb) reached := rfl

private theorem rtSyncStep_fold_subset (cb : Nat) :
    ∀ (edges : List RtSyncEdge) (acc : List Nat) (x : Nat),
      x ∈ acc → x ∈ edges.foldl (rtSyncStepFn cb) acc
  | [], _, _, hx => hx
  | e :: rest, acc, x, hx => by
    apply rtSyncStep_fold_subset cb rest
    unfold rtSyncStepFn
    split
    · exact List.mem_cons_of_mem _ hx
    · exact hx

private theorem rtSyncStep_fold_length_ge (cb : Nat) :
    ∀ (edges : List RtSyncEdge) (acc : List Nat),
      acc.length ≤ (edges.foldl (rtSyncStepFn cb) acc).length
  | [], _ => Nat.le_refl _
  | e :: rest, acc => by
    have h1 : acc.length ≤ (rtSyncStepFn cb acc e).length := by
      unfold rtSyncStepFn
      split
      · exact Nat.le_succ _
      · exact Nat.le_refl _
    exact Nat.le_trans h1 (rtSyncStep_fold_length_ge cb rest _)

private theorem rtSyncStep_fold_eq_of_length_eq (cb : Nat) :
    ∀ (edges : List RtSyncEdge) (acc : List Nat),
      (edges.foldl (rtSyncStepFn cb) acc).length = acc.length →
      edges.foldl (rtSyncStepFn cb) acc = acc
  | [], _, _ => rfl
  | e :: rest, acc, hlen => by
    rw [List.foldl_cons] at hlen ⊢
    have hge1 : acc.length ≤ (rtSyncStepFn cb acc e).length := by
      unfold rtSyncStepFn; split <;> simp
    have hge2 : (rtSyncStepFn cb acc e).length ≤ (rest.foldl (rtSyncStepFn cb) (rtSyncStepFn cb acc e)).length :=
      rtSyncStep_fold_length_ge cb rest _
    have heq1 : (rtSyncStepFn cb acc e).length = acc.length := by omega
    have hstepEq : rtSyncStepFn cb acc e = acc := by
      unfold rtSyncStepFn at heq1 ⊢
      split at heq1
      · simp at heq1
      · rename_i hneg
        simp only [hneg, Bool.false_eq_true, ↓reduceIte]
    rw [hstepEq] at hlen ⊢
    exact rtSyncStep_fold_eq_of_length_eq cb rest acc hlen

private theorem rtSyncStep_fold_nodup (cb : Nat) :
    ∀ (edges : List RtSyncEdge) (acc : List Nat),
      acc.Nodup → (edges.foldl (rtSyncStepFn cb) acc).Nodup
  | [], _, hnd => hnd
  | e :: rest, acc, hnd => by
    apply rtSyncStep_fold_nodup cb rest
    unfold rtSyncStepFn
    split
    · rename_i hcond
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcond
      rw [List.nodup_cons]
      refine ⟨fun hm => ?_, hnd⟩
      have ht := List.contains_iff_mem.mpr hm
      rw [hcond.2] at ht
      cases ht
    · exact hnd

private theorem rtSyncStep_fold_in_targets (cb : Nat) (U : List Nat) :
    ∀ (edges : List RtSyncEdge) (acc : List Nat),
      (∀ x ∈ acc, x ∈ U) →
      (∀ s ∈ edges, s.toEnc ∈ U) →
      ∀ x ∈ edges.foldl (rtSyncStepFn cb) acc, x ∈ U
  | [], _, hacc, _, x, hx => hacc x hx
  | e :: rest, acc, hacc, hedges, x, hx => by
    apply rtSyncStep_fold_in_targets cb U rest (rtSyncStepFn cb acc e) _
      (fun s hs => hedges s (List.mem_cons_of_mem e hs)) x hx
    intro y hy
    unfold rtSyncStepFn at hy
    split at hy
    · rcases List.mem_cons.mp hy with rfl | hy'
      · exact hedges e List.mem_cons_self
      · exact hacc y hy'
    · exact hacc y hy

private theorem rtSyncStep_fold_closed (cb : Nat) :
    ∀ (edges : List RtSyncEdge) (acc : List Nat) (s : RtSyncEdge),
      s ∈ edges → s.cb = cb → s.fromEnc ≠ s.toEnc → s.fromEnc ∈ acc →
      s.toEnc ∈ edges.foldl (rtSyncStepFn cb) acc
  | [], _, _, hs, _, _, _ => by cases hs
  | e :: rest, acc, s, hs, hcb, hne, hfrom => by
    rcases List.mem_cons.mp hs with rfl | hs'
    · apply rtSyncStep_fold_subset cb rest
      unfold rtSyncStepFn
      by_cases hto : acc.contains s.toEnc = true
      · have hmem : s.toEnc ∈ acc := List.contains_iff_mem.mp hto
        split
        · exact List.mem_cons_self
        · exact hmem
      · have htoNot : s.toEnc ∉ acc := fun hm => hto (List.contains_iff_mem.mpr hm)
        have hcond : (s.cb == cb && s.fromEnc != s.toEnc && acc.contains s.fromEnc && !acc.contains s.toEnc) = true := by
          simp [hcb, hne, hfrom, htoNot]
        simp only [hcond, ↓reduceIte]
        exact List.mem_cons_self
    · apply rtSyncStep_fold_closed cb rest (rtSyncStepFn cb acc e) s hs' hcb hne
      unfold rtSyncStepFn
      split
      · exact List.mem_cons_of_mem _ hfrom
      · exact hfrom

private theorem rtSyncReachLoop_subset (syncs : List RtSyncEdge) (cb : Nat) :
    ∀ (fuel : Nat) (reached : List Nat) (x : Nat),
      x ∈ reached → x ∈ rtSyncReachLoop syncs cb fuel reached
  | 0, _, _, hx => hx
  | fuel + 1, reached, x, hx => by
    unfold rtSyncReachLoop
    dsimp only
    have h1 : x ∈ rtSyncStep syncs cb reached := rtSyncStep_fold_subset cb syncs reached x hx
    split
    · exact h1
    · exact rtSyncReachLoop_subset syncs cb fuel _ x h1

private theorem rtSyncReachLoop_closed (syncs : List RtSyncEdge) (cb : Nat) :
    ∀ (fuel : Nat) (reached : List Nat),
      reached.Nodup →
      (∀ x ∈ reached, x ∈ syncs.map (·.toEnc)) →
      syncs.length < reached.length + fuel →
      ∀ s ∈ syncs, s.cb = cb → s.fromEnc ≠ s.toEnc →
        s.fromEnc ∈ rtSyncReachLoop syncs cb fuel reached →
        s.toEnc ∈ rtSyncReachLoop syncs cb fuel reached
  | 0, reached, hnd, hsub, hlt => by
    have hle : reached.length ≤ (syncs.map (·.toEnc)).length :=
      nodup_length_le_of_subset reached (syncs.map (·.toEnc)) hnd hsub
    rw [List.length_map] at hle
    omega
  | fuel + 1, reached, hnd, hsub, hlt => by
    unfold rtSyncReachLoop
    dsimp only
    split
    · rename_i hlenEq
      have hlen : (rtSyncStep syncs cb reached).length = reached.length := beq_iff_eq.mp hlenEq
      have heq : rtSyncStep syncs cb reached = reached :=
        rtSyncStep_fold_eq_of_length_eq cb syncs reached hlen
      rw [heq]
      intro s hs hcb hne hfrom
      rw [← heq]
      exact rtSyncStep_fold_closed cb syncs reached s hs hcb hne hfrom
    · rename_i hlenNe
      have hne : (rtSyncStep syncs cb reached).length ≠ reached.length := fun h =>
        hlenNe (beq_iff_eq.mpr h)
      have hge : reached.length ≤ (rtSyncStep syncs cb reached).length :=
        rtSyncStep_fold_length_ge cb syncs reached
      have hlt' : syncs.length < (rtSyncStep syncs cb reached).length + fuel := by omega
      have hnd' : (rtSyncStep syncs cb reached).Nodup :=
        rtSyncStep_fold_nodup cb syncs reached hnd
      have hsub' : ∀ x ∈ rtSyncStep syncs cb reached, x ∈ syncs.map (·.toEnc) := by
        rw [rtSyncStep_eq_foldl]
        exact rtSyncStep_fold_in_targets cb (syncs.map (·.toEnc)) syncs reached hsub
          (fun s hs => List.mem_map_of_mem hs)
      exact rtSyncReachLoop_closed syncs cb fuel (rtSyncStep syncs cb reached) hnd' hsub' hlt'

private theorem rtSyncPath_has_first_edge {syncs : List RtSyncEdge} {cb a b : Nat}
    (hp : RtSyncPath syncs cb a b) :
    ∃ s ∈ syncs, s.cb = cb ∧ s.fromEnc ≠ s.toEnc ∧ s.fromEnc = a := by
  induction hp with
  | step hs hcb hne => exact ⟨_, hs, hcb, hne, rfl⟩
  | trans _ _ ih1 _ => exact ih1

private theorem rtSyncPath_mem_of_closed {syncs : List RtSyncEdge} {cb e1 : Nat} {S : List Nat}
    (hfirst : ∀ s ∈ syncs, s.cb = cb → s.fromEnc ≠ s.toEnc → s.fromEnc = e1 → s.toEnc ∈ S)
    (hclosed : ∀ s ∈ syncs, s.cb = cb → s.fromEnc ≠ s.toEnc → s.fromEnc ∈ S → s.toEnc ∈ S)
    {a b : Nat} (hp : RtSyncPath syncs cb a b) :
    (a = e1 ∨ a ∈ S) → b ∈ S := by
  induction hp with
  | step hs hcb hne =>
    rintro (rfl | ha)
    · exact hfirst _ hs hcb hne rfl
    · exact hclosed _ hs hcb hne ha
  | trans _ _ ih1 ih2 =>
    intro ha
    exact ih2 (Or.inr (ih1 ha))

private theorem rtSyncStep_fold_sound (syncs : List RtSyncEdge) (cb e1 : Nat) :
    ∀ (edges : List RtSyncEdge) (acc : List Nat),
      (∀ s ∈ edges, s ∈ syncs) →
      (∀ x ∈ acc, RtSyncPath syncs cb e1 x) →
      ∀ x ∈ edges.foldl (rtSyncStepFn cb) acc, RtSyncPath syncs cb e1 x
  | [], _, _, hacc, x, hx => hacc x hx
  | e :: rest, acc, hedges, hacc, x, hx => by
    apply rtSyncStep_fold_sound syncs cb e1 rest (rtSyncStepFn cb acc e)
      (fun s hs => hedges s (List.mem_cons_of_mem e hs)) _ x hx
    intro y hy
    unfold rtSyncStepFn at hy
    split at hy
    · rename_i hcond
      simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, List.contains_iff_mem] at hcond
      rcases List.mem_cons.mp hy with rfl | hy'
      · exact RtSyncPath.trans (hacc e.fromEnc hcond.1.2)
          (RtSyncPath.step (hedges e List.mem_cons_self) hcond.1.1.1 hcond.1.1.2)
      · exact hacc y hy'
    · exact hacc y hy

private theorem rtSyncReachLoop_sound (syncs : List RtSyncEdge) (cb e1 : Nat) :
    ∀ (fuel : Nat) (reached : List Nat),
      (∀ x ∈ reached, RtSyncPath syncs cb e1 x) →
      ∀ x ∈ rtSyncReachLoop syncs cb fuel reached, RtSyncPath syncs cb e1 x
  | 0, _, hacc, x, hx => hacc x hx
  | fuel + 1, reached, hacc, x, hx => by
    unfold rtSyncReachLoop at hx
    dsimp only at hx
    have hstep : ∀ y ∈ rtSyncStep syncs cb reached, RtSyncPath syncs cb e1 y :=
      rtSyncStep_fold_sound syncs cb e1 syncs reached (fun _ hs => hs) hacc
    split at hx
    · exact hstep x hx
    · exact rtSyncReachLoop_sound syncs cb e1 fuel _ hstep x hx

private theorem hasCrossEncSync_iff (syncs : List RtSyncEdge) (cb e1 e2 : Nat) :
    hasCrossEncSync syncs cb e1 e2 = true ↔ RtSyncPath syncs cb e1 e2 := by
  unfold hasCrossEncSync
  dsimp only
  let rawFirst := syncs.filterMap fun s =>
    if s.cb == cb && s.fromEnc != s.toEnc && s.fromEnc == e1 then some s.toEnc else none
  let first := dedupNats rawFirst
  change (if first.isEmpty then false
          else (rtSyncReachLoop syncs cb (syncs.length + 1) first).contains e2) = true ↔
         RtSyncPath syncs cb e1 e2
  have hfirstMem : ∀ x, x ∈ first ↔
      ∃ s ∈ syncs, s.cb = cb ∧ s.fromEnc ≠ s.toEnc ∧ s.fromEnc = e1 ∧ s.toEnc = x := by
    intro x
    rw [dedupNats_mem_iff, List.mem_filterMap]
    constructor
    · rintro ⟨s, hs, hopt⟩
      split at hopt
      · rename_i hcond
        simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hcond
        exact ⟨s, hs, hcond.1.1, hcond.1.2, hcond.2, Option.some.inj hopt⟩
      · cases hopt
    · rintro ⟨s, hs, hcb, hne, hfrom, rfl⟩
      refine ⟨s, hs, ?_⟩
      have hne' : e1 ≠ s.toEnc := hfrom ▸ hne
      simp [hcb, hfrom, hne']
  constructor
  · intro ht
    split at ht
    · cases ht
    · have hmem : e2 ∈ rtSyncReachLoop syncs cb (syncs.length + 1) first :=
        List.contains_iff_mem.mp ht
      apply rtSyncReachLoop_sound syncs cb e1 (syncs.length + 1) first _ e2 hmem
      intro y hy
      obtain ⟨s, hs, hcb, hne, hfrom, rfl⟩ := (hfirstMem y).mp hy
      rw [← hfrom]
      exact RtSyncPath.step hs hcb hne
  · intro hp
    cases hempty : first.isEmpty with
    | true =>
      have hnil : first = [] := List.isEmpty_iff.mp hempty
      obtain ⟨s, hs, hcb, hne, hfrom⟩ := rtSyncPath_has_first_edge hp
      have hm : s.toEnc ∈ first := (hfirstMem s.toEnc).mpr ⟨s, hs, hcb, hne, hfrom, rfl⟩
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
        obtain ⟨s, hs, _, _, _, rfl⟩ := (hfirstMem x).mp hx
        exact List.mem_map_of_mem hs
      have hclosed := rtSyncReachLoop_closed syncs cb (syncs.length + 1) first
        (dedupNats_nodup rawFirst) hsub hlt
      have hfirstIn : ∀ s ∈ syncs, s.cb = cb → s.fromEnc ≠ s.toEnc → s.fromEnc = e1 →
          s.toEnc ∈ rtSyncReachLoop syncs cb (syncs.length + 1) first := fun s hs hcb hne hfrom =>
        rtSyncReachLoop_subset syncs cb (syncs.length + 1) first s.toEnc
          ((hfirstMem s.toEnc).mpr ⟨s, hs, hcb, hne, hfrom, rfl⟩)
      exact List.contains_iff_mem.mpr (rtSyncPath_mem_of_closed hfirstIn hclosed hp (Or.inl rfl))

theorem hasSync_iff (syncs : List RtSyncEdge) (cb e1 e2 n1 n2 : Nat) :
    hasSync syncs cb e1 e2 n1 n2 = true ↔ Synced syncs cb e1 e2 n1 n2 := by
  unfold hasSync Synced
  by_cases heq : e1 = e2
  · subst heq
    simp only [beq_self_eq_true, ↓reduceIte, ne_eq, not_true_eq_false, false_and, or_false,
      true_and, hasIntraEncBarrier, List.any_eq_true, Bool.and_eq_true, beq_iff_eq,
      decide_eq_true_eq]
    constructor
    · rintro ⟨s, hs, ⟨⟨⟨⟨⟨hcb, hf⟩, ht⟩, hsc⟩, h1⟩, h2⟩⟩
      exact ⟨s, hs, hcb, hf, ht, hsc, h1, h2⟩
    · rintro ⟨s, hs, hcb, hf, ht, hsc, h1, h2⟩
      exact ⟨s, hs, ⟨⟨⟨⟨⟨hcb, hf⟩, ht⟩, hsc⟩, h1⟩, h2⟩⟩
  · have hbeqf : (e1 == e2) = false := beq_false_of_ne heq
    simp only [hbeqf, Bool.false_eq_true, ↓reduceIte, heq, false_and, ne_eq,
      not_false_eq_true, true_and, false_or]
    exact hasCrossEncSync_iff syncs cb e1 e2

/-! ## Component Soundness Lemmas -/

private theorem checkScratchRaces_sound (ops : List AccelOpInfo) (syncs : List RtSyncEdge)
    (f : RtFinding) (hf : f ∈ checkScratchRaces ops syncs) :
    ScratchRaceSpec ops syncs f := by
  unfold checkScratchRaces at hf
  rw [List.mem_flatMap] at hf
  obtain ⟨a, ha, hf⟩ := hf
  rw [List.mem_filterMap] at hf
  obtain ⟨b, hb, hfb⟩ := hf
  split at hfb
  · rename_i hrace
    have hfeq : mkScratchRaceFinding a b = f := Option.some.inj hfb
    unfold isScratchRace at hrace
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      beq_iff_eq, bne_iff_ne, decide_eq_true_eq] at hrace
    obtain ⟨⟨⟨⟨⟨⟨hcb, hn⟩, hnz⟩, hsuid⟩, huntr⟩, hov⟩, hnosync⟩ := hrace
    have hbytes : BytesOverlap a.scratchOff a.scratchLen b.scratchOff b.scratchLen :=
      (rangesOverlap_iff ..).mp hov
    have hns : ¬ Synced syncs a.cb a.enc b.enc a.n b.n := fun hs => by
      have ht := (hasSync_iff ..).mpr hs
      rw [hnosync] at ht
      exact Bool.false_ne_true ht
    subst hfeq
    exact ⟨a, ha, b, hb, hcb, hn, hnz, hsuid, huntr, hbytes, hns,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · cases hfb

private theorem checkBlasTlasHazards_sound (ops : List AccelOpInfo) (syncs : List RtSyncEdge)
    (f : RtFinding) (hf : f ∈ checkBlasTlasHazards ops syncs) :
    BlasTlasHazardSpec ops syncs f := by
  unfold checkBlasTlasHazards at hf
  rw [List.mem_flatMap] at hf
  obtain ⟨blas, hblas, hf⟩ := hf
  rw [List.mem_filterMap] at hf
  obtain ⟨tlas, htlas, hfb⟩ := hf
  split at hfb
  · rename_i hhaz
    have hfeq : mkBlasTlasFinding blas tlas = f := Option.some.inj hfb
    unfold isBlasTlasHazard at hhaz
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      beq_iff_eq, bne_iff_ne, decide_eq_true_eq, List.contains_iff_mem] at hhaz
    obtain ⟨⟨⟨⟨⟨⟨hcb, hn⟩, hnz⟩, href⟩, huntr⟩, henc⟩, hnosync⟩ := hhaz
    have hns : ¬ Synced syncs blas.cb blas.enc tlas.enc blas.n tlas.n := fun hs => by
      have ht := (hasSync_iff ..).mpr hs
      rw [hnosync] at ht
      exact Bool.false_ne_true ht
    subst hfeq
    exact ⟨blas, hblas, tlas, htlas, hcb, hn, hnz, href, huntr, henc, hns,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · cases hfb

private theorem checkBlasDispatchHazards_sound (ops : List AccelOpInfo)
    (reads : List RtDispatchRead) (syncs : List RtSyncEdge)
    (f : RtFinding) (hf : f ∈ checkBlasDispatchHazards ops reads syncs) :
    BlasDispatchHazardSpec ops reads syncs f := by
  unfold checkBlasDispatchHazards at hf
  rw [List.mem_flatMap] at hf
  obtain ⟨op, hop, hf⟩ := hf
  rw [List.mem_filterMap] at hf
  obtain ⟨d, hd, hfb⟩ := hf
  split at hfb
  · rename_i hhaz
    have hfeq : mkBlasDispatchFinding op d = f := Option.some.inj hfb
    unfold isBlasDispatchHazard at hhaz
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      beq_iff_eq, bne_iff_ne, decide_eq_true_eq, List.contains_iff_mem] at hhaz
    obtain ⟨⟨⟨⟨⟨⟨hcb, hn⟩, hnz⟩, hacc⟩, huntr⟩, henc⟩, hnosync⟩ := hhaz
    have hns : ¬ Synced syncs op.cb op.enc d.enc op.n d.n := fun hs => by
      have ht := (hasSync_iff ..).mpr hs
      rw [hnosync] at ht
      exact Bool.false_ne_true ht
    subst hfeq
    exact ⟨op, hop, d, hd, hcb, hn, hnz, hacc, huntr, henc, hns,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · cases hfb

private theorem checkIftSlotOobs_sound (ifts : List IftInfo) (iftAccs : List IftAccessInfo)
    (f : RtFinding) (hf : f ∈ checkIftSlotOobs ifts iftAccs) :
    IftSlotOobSpec ifts iftAccs f := by
  unfold checkIftSlotOobs at hf
  rw [List.mem_filterMap] at hf
  obtain ⟨acc, hacc, hfb⟩ := hf
  split at hfb
  · rename_i hoob
    have hfeq : mkIftSlotOobFinding acc = f := Option.some.inj hfb
    unfold isIftSlotOob at hoob
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, List.any_eq_true, beq_iff_eq,
      decide_eq_true_eq] at hoob
    obtain ⟨huidNz, t, ht, huid, hcap⟩ := hoob
    subst hfeq
    exact ⟨acc, hacc, t, ht, huidNz, huid, hcap, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · cases hfb

/-! ## Headline Theorems -/

/-- **Headline soundness**: every finding emitted by `checkRaytrace` witnesses a genuine
`RtSpecViolation` (overlapping unsynchronized scratch ranges, unsynchronized cross-encoder
BLAS/TLAS/copy/compact or accel-to-dispatch hazard, or out-of-bounds IFT slot access). -/
theorem checkRaytrace_sound (ops : List AccelOpInfo) (reads : List RtDispatchRead)
    (ifts : List IftInfo) (iftAccs : List IftAccessInfo) (syncs : List RtSyncEdge)
    (f : RtFinding) (hf : f ∈ checkRaytrace ops reads ifts iftAccs syncs) :
    RtSpecViolation ops reads ifts iftAccs syncs f := by
  unfold checkRaytrace at hf
  simp only [List.mem_append] at hf
  rcases hf with ((h1 | h2) | h3) | h4
  · exact Or.inl (checkScratchRaces_sound ops syncs f h1)
  · exact Or.inr (Or.inl (checkBlasTlasHazards_sound ops syncs f h2))
  · exact Or.inr (Or.inr (Or.inl (checkBlasDispatchHazards_sound ops reads syncs f h3)))
  · exact Or.inr (Or.inr (Or.inr (checkIftSlotOobs_sound ifts iftAccs f h4)))

/-- **Zero false positives**: when no `RtSpecViolation` holds for any finding,
`checkRaytrace` returns the empty list `[]`. -/
theorem checkRaytrace_clean_of_no_violation (ops : List AccelOpInfo) (reads : List RtDispatchRead)
    (ifts : List IftInfo) (iftAccs : List IftAccessInfo) (syncs : List RtSyncEdge)
    (hnone : ∀ f, ¬ RtSpecViolation ops reads ifts iftAccs syncs f) :
    checkRaytrace ops reads ifts iftAccs syncs = [] := by
  cases h : checkRaytrace ops reads ifts iftAccs syncs with
  | nil => rfl
  | cons f fs =>
    have hf : f ∈ checkRaytrace ops reads ifts iftAccs syncs := by
      rw [h]
      exact List.mem_cons_self
    exact absurd (checkRaytrace_sound ops reads ifts iftAccs syncs f hf) (hnone f)

end AIRLean.Hazard.RaytraceCheck
