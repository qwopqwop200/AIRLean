import AIRLean.Check.BarUniformDefs
import AIRLean.Model.Barriers

/-!
# Loop-Carried Barrier Uniformity Certificate & Divergent-Barrier Witness Proofs

Soundness proofs for `checkBarUniformCertB` and `checkDivergentBarrierWitnessB`, bridged to
`AIRLean.Barriers` (`barrier_progress`, `same_sites_no_report`, `barrier_deadlock`).
-/

namespace AIRLean.Check.BarUniform

open AIRLean.Barriers

/-- Two structured execution paths `p1, p2` through `cfg` conforming to `cfg`'s uniform branches. -/
inductive UniformConforming (cfg : BarUniformCfg) (blockUniform : Array Bool) :
    List Nat → List Nat → Prop where
  | nil : UniformConforming cfg blockUniform [] []
  | uniformStep {u : Nat} {r1 r2 : List Nat}
      (hu : u < cfg.blocks.size) (huni : blockUniform[u]! = true)
      (hrest : UniformConforming cfg blockUniform r1 r2) :
      UniformConforming cfg blockUniform (u :: r1) (u :: r2)
  | divergeRejoin {u : Nat} {d1 d2 r1 r2 : List Nat}
      (hu : u < cfg.blocks.size) (huni : blockUniform[u]! = true)
      (hd1 : ∀ x ∈ d1, x < cfg.blocks.size ∧ blockUniform[x]! = false)
      (hd2 : ∀ x ∈ d2, x < cfg.blocks.size ∧ blockUniform[x]! = false)
      (hrest : UniformConforming cfg blockUniform r1 r2) :
      UniformConforming cfg blockUniform (u :: (d1 ++ r1)) (u :: (d2 ++ r2))

private theorem barriersOnPath_nonUniform_nil {cfg : BarUniformCfg} {blockUniform : Array Bool}
    (hcert : checkBarUniformCertB cfg blockUniform = true) :
    ∀ {ds : List Nat}, (∀ x ∈ ds, x < cfg.blocks.size ∧ blockUniform[x]! = false) →
      barriersOnPath cfg ds = []
  | [], _ => rfl
  | x :: xs, h => by
    have ⟨hxLt, hxFalse⟩ := h x List.mem_cons_self
    simp only [checkBarUniformCertB, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hcert
    have hblk := hcert.2 x hxLt
    simp only [hxFalse, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, List.isEmpty_iff,
      getElem!_pos cfg.blocks x hxLt] at hblk
    simpa [barriersOnPath, getElem?_pos cfg.blocks x hxLt, hblk.1] using
      barriersOnPath_nonUniform_nil (by simpa [checkBarUniformCertB, Bool.and_eq_true, List.all_eq_true, List.mem_range] using hcert)
        fun y hy => h y (List.mem_cons_of_mem _ hy)

/-- Certified uniform paths execute the exact same sequence of barrier sites. -/
theorem barUniform_cert_sound {cfg : BarUniformCfg} {blockUniform : Array Bool}
    (hcert : checkBarUniformCertB cfg blockUniform = true)
    {p1 p2 : List Nat} (hconf : UniformConforming cfg blockUniform p1 p2) :
    barriersOnPath cfg p1 = barriersOnPath cfg p2 := by
  induction hconf with
  | nil => rfl
  | uniformStep _ _ _ ih => simp only [barriersOnPath, List.flatMap_cons] at ih ⊢; rw [ih]
  | divergeRejoin _ _ hd1 hd2 _ ih =>
    have h1 := barriersOnPath_nonUniform_nil hcert hd1
    have h2 := barriersOnPath_nonUniform_nil hcert hd2
    simp only [barriersOnPath, List.flatMap_cons, List.flatMap_append] at h1 h2 ih ⊢
    rw [h1, h2, List.nil_append, List.nil_append, ih]

/-- Bridge to `AIRLean.Barriers.barrier_progress` and `same_sites_no_report`. -/
theorem barUniform_cert_implies_barrier_progress {ι : Type} [DecidableEq ι] [Enum ι] [Nonempty ι]
    {cfg : BarUniformCfg} {blockUniform : Array Bool}
    (hcert : checkBarUniformCertB cfg blockUniform = true)
    (prog : ι → List (Instr Nat)) (pathOf : ι → List Nat) (refPath : List Nat)
    (hmatch : ∀ i, sites (prog i) = barriersOnPath cfg (pathOf i))
    (hconf : ∀ i, UniformConforming cfg blockUniform (pathOf i) refPath) :
    (∀ pc, ReflTransGen (SStep prog) start pc → Stuck (SStep prog) pc → Done prog pc) ∧
    (∀ pc, ReflTransGen (SStep prog) start pc → ∀ i j t1 t2,
      cur prog pc i = some (.bar t1) → cur prog pc j = some (.bar t2) → t1 = t2) := by
  have hsame : ∀ i j, sites (prog i) = sites (prog j) := fun i j => by
    rw [hmatch i, hmatch j, barUniform_cert_sound hcert (hconf i), barUniform_cert_sound hcert (hconf j)]
  exact ⟨(barrier_progress (prog := prog) fun i j => congrArg List.length (hsame i j)).2.1,
    fun _ hr _ _ _ _ hi hj => same_sites_no_report (prog := prog) hsame hr hi hj⟩

private theorem findSiteMismatch_sound :
    ∀ (idx : Nat) (xs ys : List Nat) {k a b : Nat},
      findSiteMismatch idx xs ys = some (k, a, b) →
      idx ≤ k ∧ xs[k - idx]? = some a ∧ ys[k - idx]? = some b ∧ a ≠ b
  | idx, a :: xs, b :: ys, k, sa, sb, h => by
    unfold findSiteMismatch at h; split at h
    · rename_i hne; cases h; exact ⟨Nat.le_refl _, by simp, by simp, by simpa [bne_iff_ne] using hne⟩
    · obtain ⟨hle, hxs, hys, hne⟩ := findSiteMismatch_sound (idx + 1) xs ys h
      have hd : k - idx = (k - (idx + 1)) + 1 := by omega
      exact ⟨by omega, by rw [hd, List.getElem?_cons_succ]; exact hxs,
        by rw [hd, List.getElem?_cons_succ]; exact hys, hne⟩
  | _, [], _, _, _, _, h | _, _ :: _, [], _, _, _, h => by simp [findSiteMismatch] at h

/-- Soundness of concrete divergent-barrier witness checker. -/
theorem divergentBarrier_witness_sound (w : BarTraceWitness) (kind : DivergentKind)
    (h : checkDivergentBarrierWitnessB w = some kind) :
    w.threadA ≠ w.threadB ∧ w.sitesA ≠ w.sitesB ∧
    match kind with
    | .exitWhilePeerParked cA cB =>
        cA = w.sitesA.length ∧ cB = w.sitesB.length ∧ w.sitesA.length ≠ w.sitesB.length
    | .mismatchedSite ep sA sB =>
        w.sitesA[ep]? = some sA ∧ w.sitesB[ep]? = some sB ∧ sA ≠ sB := by
  unfold checkDivergentBarrierWitnessB at h
  split at h; · cases h
  rename_i hneq; have hth : w.threadA ≠ w.threadB := by simpa [beq_iff_eq] using hneq
  split at h
  · rename_i hlenB; have hlen : w.sitesA.length ≠ w.sitesB.length := by simpa [bne_iff_ne] using hlenB
    cases h; exact ⟨hth, fun heq => hlen (congrArg List.length heq), rfl, rfl, hlen⟩
  · cases hm : findSiteMismatch 0 w.sitesA w.sitesB with
    | none => simp [hm] at h
    | some p =>
      rcases p with ⟨ep, sa, sb⟩; simp only [hm, Option.map_some, Option.some.injEq] at h; subst h
      obtain ⟨_, hsa, hsb, hne⟩ := findSiteMismatch_sound 0 w.sitesA w.sitesB hm
      simp only [Nat.sub_zero] at hsa hsb
      exact ⟨hth, fun heq => hne (Option.some.inj (by rw [← hsa, heq, hsb])), hsa, hsb, hne⟩

/-- Deadlock bridge to `AIRLean.Barriers.barrier_deadlock` for `exitWhilePeerParked`. -/
theorem divergentBarrier_exitWhilePeerParked_deadlock {ι : Type} [DecidableEq ι] [Enum ι]
    (prog : ι → List (Instr Nat)) (i j : ι) (w : BarTraceWitness) {cA cB : Nat}
    (h : checkDivergentBarrierWitnessB w = some (.exitWhilePeerParked cA cB))
    (hA : sites (prog i) = w.sitesA) (hB : sites (prog j) = w.sitesB) :
    ∀ pc, ReflTransGen (SStep prog) start pc → ¬ Done prog pc := by
  have ⟨_, _, _, _, hlenNe⟩ := divergentBarrier_witness_sound w (.exitWhilePeerParked cA cB) h
  rw [← hA, ← hB] at hlenNe
  exact (barrier_deadlock (prog := prog) (i := i) (j := j) hlenNe).1

/-- Static failure alone NEVER yields `DEFINITE`. -/
theorem staticOnly_never_definite (ok : Bool) : classifyBarUniform ok none ≠ .definite := by
  cases ok <;> decide

end AIRLean.Check.BarUniform
