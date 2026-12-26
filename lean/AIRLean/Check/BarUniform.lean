import AIRLean.Check.BarUniformDefs
import AIRLean.Model.Barriers

/-!
# Loop-Carried Barrier Uniformity Certificate & Divergent-Barrier Witness Checker

Soundness proofs for `checkBarUniformCertB` and `checkDivergentBarrierWitnessB`, bridged to
`AIRLean.Barriers` (`barrier_progress`, `same_sites_no_report`, `barrier_deadlock`). Runtime
definitions live in `AIRLean.Check.BarUniformDefs`.

All definitions are total (0 `partial def`, 0 `sorry`, standard 3 axioms only).
-/

namespace AIRLean.Check.BarUniform

open AIRLean.Barriers

/-- Two structured execution paths `p1, p2` through `cfg` that conform to `cfg`'s uniform branches:
* At a uniform block with `condUniform = true`, both threads take the exact same next block `v`
  (or both return).
* At a uniform block with `condUniform = false` and `joinBlock? = some j`, each thread takes a
  finite (possibly distinct) path through non-uniform blocks (all with `blockUniform[x]! = false`)
  before reconverging at `j` (or both return via non-uniform blocks with zero barriers). -/
inductive UniformConforming (cfg : BarUniformCfg) (blockUniform : Array Bool) :
    List Nat → List Nat → Prop where
  | nil : UniformConforming cfg blockUniform [] []
  | uniformStep {u : Nat} {r1 r2 : List Nat}
      (hu : u < cfg.blocks.size)
      (huni : blockUniform[u]! = true)
      (hrest : UniformConforming cfg blockUniform r1 r2) :
      UniformConforming cfg blockUniform (u :: r1) (u :: r2)
  | divergeRejoin {u : Nat} {d1 d2 r1 r2 : List Nat}
      (hu : u < cfg.blocks.size)
      (huni : blockUniform[u]! = true)
      (hd1 : ∀ x ∈ d1, x < cfg.blocks.size ∧ blockUniform[x]! = false)
      (hd2 : ∀ x ∈ d2, x < cfg.blocks.size ∧ blockUniform[x]! = false)
      (hrest : UniformConforming cfg blockUniform r1 r2) :
      UniformConforming cfg blockUniform (u :: (d1 ++ r1)) (u :: (d2 ++ r2))

private theorem barriersOnPath_nonUniform_nil {cfg : BarUniformCfg} {blockUniform : Array Bool}
    (hcert : checkBarUniformCertB cfg blockUniform = true) :
    ∀ {ds : List Nat},
      (∀ x ∈ ds, x < cfg.blocks.size ∧ blockUniform[x]! = false) →
      barriersOnPath cfg ds = []
  | [], _ => rfl
  | x :: xs, h => by
    have ⟨hxLt, hxFalse⟩ := h x List.mem_cons_self
    have hcert' := hcert
    unfold checkBarUniformCertB at hcert'
    simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range] at hcert'
    have hblk := hcert'.2 x hxLt
    rw [hxFalse] at hblk
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, List.isEmpty_iff] at hblk
    have hrec := barriersOnPath_nonUniform_nil hcert (fun y hy => h y (List.mem_cons_of_mem _ hy))
    unfold barriersOnPath at hrec ⊢
    simp only [List.flatMap_cons, getElem?_pos cfg.blocks x hxLt, Option.map_some, Option.getD_some,
      getElem!_pos cfg.blocks x hxLt] at hblk ⊢
    rw [hblk.1, List.nil_append]
    exact hrec

/-- **Headline Theorem 1 (`barUniform_cert_sound`)**:
if `checkBarUniformCertB cfg blockUniform = true`, then for EVERY pair of conforming thread traces
`p1, p2`:
1. Both threads execute the **exact same sequence of barrier sites**:
   `barriersOnPath cfg p1 = barriersOnPath cfg p2`.
2. Lifting to `AIRLean.Barriers`, any threadgroup whose threads' barrier traces all conform to `p1`
   satisfies both `barrier_progress` (no deadlock under Metal `SStep`) and `same_sites_no_report`
   (zero barrier-divergence reports). -/
theorem barUniform_cert_sound {cfg : BarUniformCfg} {blockUniform : Array Bool}
    (hcert : checkBarUniformCertB cfg blockUniform = true)
    {p1 p2 : List Nat} (hconf : UniformConforming cfg blockUniform p1 p2) :
    barriersOnPath cfg p1 = barriersOnPath cfg p2 := by
  induction hconf with
  | nil => rfl
  | uniformStep _ _ _ ih =>
    simp only [barriersOnPath, List.flatMap_cons]
    exact congrArg (_ ++ ·) ih
  | divergeRejoin _ _ hd1 hd2 _ ih =>
    have h1 := barriersOnPath_nonUniform_nil hcert hd1
    have h2 := barriersOnPath_nonUniform_nil hcert hd2
    unfold barriersOnPath at h1 h2 ih ⊢
    simp only [List.flatMap_cons, List.flatMap_append]
    rw [h1, h2, List.nil_append, List.nil_append, ih]

/-- Direct bridge to `AIRLean.Barriers.barrier_progress` and `same_sites_no_report`:
when every thread `i` in a finite threadgroup `ι` has barrier sites equal to a certified uniform
path `barriersOnPath cfg (pathOf i)` conforming to a reference path `refPath`, every Metal-spec
`SStep` execution terminates cleanly with zero barrier divergence. -/
theorem barUniform_cert_implies_barrier_progress {ι : Type} [DecidableEq ι] [Enum ι] [Nonempty ι]
    {cfg : BarUniformCfg} {blockUniform : Array Bool}
    (hcert : checkBarUniformCertB cfg blockUniform = true)
    (prog : ι → List (Instr Nat)) (pathOf : ι → List Nat) (refPath : List Nat)
    (hmatch : ∀ i, sites (prog i) = barriersOnPath cfg (pathOf i))
    (hconf : ∀ i, UniformConforming cfg blockUniform (pathOf i) refPath) :
    (∀ pc, ReflTransGen (SStep prog) start pc → Stuck (SStep prog) pc → Done prog pc) ∧
    (∀ pc, ReflTransGen (SStep prog) start pc → ∀ i j t1 t2,
      cur prog pc i = some (.bar t1) → cur prog pc j = some (.bar t2) → t1 = t2) := by
  have hsame : ∀ i j, sites (prog i) = sites (prog j) := by
    intro i j
    rw [hmatch i, hmatch j, barUniform_cert_sound hcert (hconf i),
      barUniform_cert_sound hcert (hconf j)]
  have hlen : ∀ i j, (sites (prog i)).length = (sites (prog j)).length :=
    fun i j => congrArg List.length (hsame i j)
  exact ⟨(barrier_progress (prog := prog) hlen).2.1,
    fun _ hr _ _ _ _ hi hj => same_sites_no_report (prog := prog) hsame hr hi hj⟩

/-! ## Concrete Divergent-Barrier Witness Soundness -/

private theorem findSiteMismatch_sound :
    ∀ (idx : Nat) (xs ys : List Nat) {k a b : Nat},
      findSiteMismatch idx xs ys = some (k, a, b) →
      idx ≤ k ∧ xs[k - idx]? = some a ∧ ys[k - idx]? = some b ∧ a ≠ b
  | _, [], [], _, _, _, h => by simp [findSiteMismatch] at h
  | _, _ :: _, [], _, _, _, h => by simp [findSiteMismatch] at h
  | _, [], _ :: _, _, _, _, h => by simp [findSiteMismatch] at h
  | idx, a :: xs, b :: ys, k, sa, sb, h => by
    unfold findSiteMismatch at h
    split at h
    · rename_i hne
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      simp only [Nat.sub_self, List.getElem?_cons_zero]
      exact ⟨Nat.le_refl _, trivial, trivial, by simpa [bne_iff_ne] using hne⟩
    · obtain ⟨hle, hxs, hys, hne⟩ := findSiteMismatch_sound (idx + 1) xs ys h
      have hpos : ∃ d, k - idx = d + 1 ∧ d = k - (idx + 1) := ⟨k - (idx + 1), by omega, rfl⟩
      obtain ⟨d, hd1, hd2⟩ := hpos
      refine ⟨by omega, ?_, ?_, hne⟩
      · rw [hd1]; simp only [List.getElem?_cons_succ]; rw [hd2]; exact hxs
      · rw [hd1]; simp only [List.getElem?_cons_succ]; rw [hd2]; exact hys

/-- **Headline Theorem 2 (`divergentBarrier_witness_sound`)**:
if `checkDivergentBarrierWitnessB w = some kind`, then `w.threadA ≠ w.threadB` and
`w.sitesA ≠ w.sitesB`, with:
* `exitWhilePeerParked cA cB`: `w.sitesA.length ≠ w.sitesB.length` (so under `AIRLean.Barriers`,
  `barrier_deadlock` proves NO Metal-spec `SStep` execution can ever finish!),
* `mismatchedSite ep sA sB`: `w.sitesA[ep]? = some sA ∧ w.sitesB[ep]? = some sB ∧ sA ≠ sB`. -/
theorem divergentBarrier_witness_sound (w : BarTraceWitness) (kind : DivergentKind)
    (h : checkDivergentBarrierWitnessB w = some kind) :
    w.threadA ≠ w.threadB ∧ w.sitesA ≠ w.sitesB ∧
    match kind with
    | .exitWhilePeerParked cA cB =>
        cA = w.sitesA.length ∧ cB = w.sitesB.length ∧ w.sitesA.length ≠ w.sitesB.length
    | .mismatchedSite ep sA sB =>
        w.sitesA[ep]? = some sA ∧ w.sitesB[ep]? = some sB ∧ sA ≠ sB := by
  unfold checkDivergentBarrierWitnessB at h
  split at h
  · cases h
  · rename_i hneTh
    have hth : w.threadA ≠ w.threadB := by simpa [beq_iff_eq] using hneTh
    split at h
    · rename_i hlenNe
      have hlen : w.sitesA.length ≠ w.sitesB.length := by simpa [bne_iff_ne] using hlenNe
      simp only [Option.some.injEq] at h
      subst h
      exact ⟨hth, fun heq => hlen (congrArg List.length heq), rfl, rfl, hlen⟩
    · cases hm : findSiteMismatch 0 w.sitesA w.sitesB with
      | none => rw [hm] at h; cases h
      | some triple =>
        rcases triple with ⟨ep, sa, sb⟩
        rw [hm] at h
        simp only [Option.some.injEq] at h
        subst h
        obtain ⟨_, hsa, hsb, hne⟩ := findSiteMismatch_sound 0 w.sitesA w.sitesB hm
        simp only [Nat.sub_zero] at hsa hsb
        refine ⟨hth, ?_, hsa, hsb, hne⟩
        intro heq
        rw [heq] at hsa
        rw [hsa] at hsb
        exact hne (Option.some.inj hsb)

/-- Direct deadlock bridge to `AIRLean.Barriers.barrier_deadlock` for `exitWhilePeerParked`:
if `checkDivergentBarrierWitnessB w = some (.exitWhilePeerParked _ _)` and `prog` realizes
`w.sitesA` and `w.sitesB` on threads `i, j`, then NO Metal-spec `SStep` execution can ever finish. -/
theorem divergentBarrier_exitWhilePeerParked_deadlock {ι : Type} [DecidableEq ι] [Enum ι]
    (prog : ι → List (Instr Nat)) (i j : ι) (w : BarTraceWitness) {cA cB : Nat}
    (h : checkDivergentBarrierWitnessB w = some (.exitWhilePeerParked cA cB))
    (hA : sites (prog i) = w.sitesA) (hB : sites (prog j) = w.sitesB) :
    ∀ pc, ReflTransGen (SStep prog) start pc → ¬ Done prog pc := by
  have ⟨_, _, _, _, hlenNe⟩ := divergentBarrier_witness_sound w (.exitWhilePeerParked cA cB) h
  rw [← hA, ← hB] at hlenNe
  exact (barrier_deadlock (prog := prog) (i := i) (j := j) hlenNe).1

/-- Static failure alone NEVER yields `DEFINITE`. -/
theorem staticOnly_never_definite (ok : Bool) :
    classifyBarUniform ok none ≠ .definite := by
  cases ok <;> decide

end AIRLean.Check.BarUniform
