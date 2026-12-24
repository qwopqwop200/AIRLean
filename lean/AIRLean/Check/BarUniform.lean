import Lean.Data.Json
import AIRLean.Model.Barriers
import AIRLean.IR.CFG

/-!
# Loop-Carried Barrier Uniformity Certificate & Divergent-Barrier Witness Checker

Two complementary, strictly separated layers enforcing zero false positives:

1. **Static Loop-Carried Uniformity Certificate (`checkBarUniformCertB`)**:
   Tracks `Uniform(scope)` (`scope ∈ {simdgroup, threadgroup}`) across CFG blocks and loop headers.
   * When `checkBarUniformCertB cfg blockUniform = true`, every barrier lies in a uniform block
     and every non-uniform branch region is barrier-free before its unique reconvergence block.
     This certifies that ALL threads in the scope execute the EXACT SAME sequence of barrier call
     sites (`barUniform_cert_sound`), bridging directly to `AIRLean.Barriers.barrier_progress` and
     `AIRLean.Barriers.same_sites_no_report`.
   * When `checkBarUniformCertB` fails, the static pass acts ONLY as a candidate generator (`SUSPECT`
     lead, NEVER `DEFINITE`!).

2. **Concrete Divergent-Barrier Witness Checker (`checkDivergentBarrierWitnessB`)**:
   Emits `DEFINITE` ONLY when given a concrete two-thread/two-lane witness trace where two distinct
   peers (`threadA ≠ threadB`) either arrive at mismatched barrier sites at the same epoch or exit
   with a peer still parked at a barrier (`divergentBarrier_witness_sound`, bridged directly to
   `AIRLean.Barriers.barrier_deadlock`).

All definitions are total (0 `partial def`, 0 `sorry`, standard 3 axioms only).
-/

namespace AIRLean.Check.BarUniform

open Lean (Json)
open AIRLean.Barriers

/-- Synchronization scope for barrier uniformity tracking. -/
inductive UniformScope where
  | simdgroup
  | threadgroup
  deriving Repr, DecidableEq, Inhabited

/-- Finding tier: static uniformity failure is strictly `suspect`; only a verified concrete
witness trace produces `definite`. -/
inductive BarTier where
  | safe
  | suspect
  | definite
  deriving Repr, DecidableEq, Inhabited

/-- Block metadata for loop-carried barrier uniformity verification.
* `condUniform = true`: the block's branch / loop-exit condition is uniform across `scope` (all
  threads in `scope` take the same successor, including loop back-edges).
* `condUniform = false`: thread-dependent branch; `joinBlock?` gives the reconvergence target
  where uniformity is restored provided the divergent region executes zero barriers.
* `barriers`: ordered list of barrier call-site IDs executed unconditionally in this block. -/
structure CfgBlockSpec where
  id           : Nat
  succs        : List Nat := []
  isLoopHeader : Bool := false
  condUniform  : Bool := true
  joinBlock?   : Option Nat := none
  barriers     : List Nat := []
  deriving Repr, DecidableEq, Inhabited

/-- CFG with scope and entry block for barrier uniformity certification. -/
structure BarUniformCfg where
  scope  : UniformScope := .threadgroup
  entry  : Nat := 0
  blocks : Array CfgBlockSpec
  deriving Repr, DecidableEq, Inhabited

/-- Executable verifier for an inductive loop-carried uniformity certificate `blockUniform`:
1. `blockUniform.size == cfg.blocks.size`, `cfg.entry < n`, and `blockUniform[cfg.entry]! = true`.
2. Every block `u < n` containing a barrier has `blockUniform[u]! = true` (no barrier in a
   non-uniform block).
3. Every block `u < n` with `blockUniform[u]! = true` satisfies:
   * if `u.condUniform = true`: every successor `v ∈ u.succs` has `v < n` and `blockUniform[v]! = true`;
   * if `u.condUniform = false`: `u.joinBlock? = some j` with `j < n` and `blockUniform[j]! = true`,
     and every successor `v ∈ u.succs` has `v < n` and (`v = j ∨ blockUniform[v]! = false`).
4. Every non-uniform block `x < n` (`blockUniform[x]! = false`) has `x.barriers = []` and every
   successor `v ∈ x.succs` has `v < n`. -/
def checkBarUniformCertB (cfg : BarUniformCfg) (blockUniform : Array Bool) : Bool :=
  let n := cfg.blocks.size
  (blockUniform.size == n) &&
  decide (cfg.entry < n) &&
  blockUniform.getD cfg.entry false &&
  (List.range n).all fun u =>
    let blk := cfg.blocks[u]!
    if blockUniform[u]! then
      if blk.condUniform then
        blk.succs.all fun v => decide (v < n) && blockUniform.getD v false
      else
        match blk.joinBlock? with
        | none => false
        | some j =>
          decide (j < n) && blockUniform.getD j false &&
          blk.succs.all fun v => decide (v < n) && (v == j || !blockUniform.getD v false)
    else
      blk.barriers.isEmpty &&
      blk.succs.all fun v => decide (v < n)

/-- Concatenate all barrier sites executed along a block path `path`. -/
def barriersOnPath (cfg : BarUniformCfg) (path : List Nat) : List Nat :=
  path.flatMap fun id => (cfg.blocks[id]?).map (·.barriers) |>.getD []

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

/-! ## Concrete Divergent-Barrier Witness Checker (`DEFINITE` Only on Witness) -/

/-- Classification of a concrete divergent-barrier witness. -/
inductive DivergentKind where
  | mismatchedSite (epoch siteA siteB : Nat)
  | exitWhilePeerParked (countA countB : Nat)
  deriving Repr, DecidableEq, Inhabited

/-- Concrete two-peer barrier-site trace witness from an executed launch. -/
structure BarTraceWitness where
  scope   : UniformScope := .threadgroup
  threadA : Nat
  threadB : Nat
  sitesA  : List Nat
  sitesB  : List Nat
  deriving Repr, DecidableEq, Inhabited

/-- Find the first epoch index where `xs` and `ys` diverge on barrier site ID. -/
def findSiteMismatch (idx : Nat) : List Nat → List Nat → Option (Nat × Nat × Nat)
  | [], [] => none
  | a :: xs, b :: ys =>
    if a != b then some (idx, a, b) else findSiteMismatch (idx + 1) xs ys
  | _, _ => none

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

/-- **Executable Divergent-Barrier Witness Checker**:
returns `some kind` (`DEFINITE`) ONLY when `w.threadA ≠ w.threadB` and either:
* `w.sitesA.length ≠ w.sitesB.length` (`exitWhilePeerParked`), or
* `w.sitesA` and `w.sitesB` arrive at different barrier call sites at some epoch (`mismatchedSite`). -/
def checkDivergentBarrierWitnessB (w : BarTraceWitness) : Option DivergentKind :=
  if w.threadA == w.threadB then none
  else if w.sitesA.length != w.sitesB.length then
    some (.exitWhilePeerParked w.sitesA.length w.sitesB.length)
  else
    match findSiteMismatch 0 w.sitesA w.sitesB with
    | some (ep, sa, sb) => some (.mismatchedSite ep sa sb)
    | none => none

/-- Classify a barrier uniformity check result:
* Static cert passes => `safe`
* Static cert fails with NO concrete witness => `suspect` (NEVER `definite`)
* Concrete witness verified => `definite`. -/
def classifyBarUniform (staticCertOk : Bool) (wit? : Option BarTraceWitness) : BarTier :=
  match wit? with
  | some w =>
    if (checkDivergentBarrierWitnessB w).isSome then .definite
    else if staticCertOk then .safe else .suspect
  | none =>
    if staticCertOk then .safe else .suspect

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

/-! ## JSON Serialization -/

def BarTier.toString : BarTier → String
  | .safe => "safe"
  | .suspect => "suspect"
  | .definite => "definite"

def BarTraceWitness.toJson (w : BarTraceWitness) : Json :=
  Json.mkObj [
    ("thread_a", Json.num w.threadA),
    ("thread_b", Json.num w.threadB),
    ("sites_a", Json.arr (w.sitesA.toArray.map fun (x : Nat) => Json.num x)),
    ("sites_b", Json.arr (w.sitesB.toArray.map fun (x : Nat) => Json.num x)),
    ("definite_divergent", Json.bool (checkDivergentBarrierWitnessB w).isSome)
  ]

end AIRLean.Check.BarUniform
