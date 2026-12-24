/-!
# Symbolic Partial-Threadgroup & Missing `if (gid < N)` Tail Witness Checker

Pure Lean 4 symbolic witness generator and soundness proofs for partial-threadgroup tail
out-of-bounds bugs on Apple Metal GPUs:
* Under `dispatchThreadgroups(grid, tpt)`, the GPU launches `grid * tpt` threads; when `bufElems`
  is smaller than `grid * tpt` and the kernel omits an `if (gid < N)` bounds guard, an active
  thread in the edge threadgroup reaches `gid >= bufElems`.
* Under `dispatchThreads(grid, tpt)`, the GPU launches `grid` active threads with a partial edge
  threadgroup whenever `grid % tpt ≠ 0`; if `grid > bufElems` without a guard, `gid >= bufElems`
  likewise executes out of bounds.

## Proved Theorems
* `partialTg_witness_oob`: every witness emitted by `checkPartialTg` is a genuinely active thread
  (`tidInTg < tpt`, `gid = tgId * tpt + tidInTg < totalThreads`) whose access is unguarded and
  out of bounds (`gid ≥ bufElems`).
* `guarded_never_partial_oob`: a guarded kernel (`hasGuard = true`) never triggers a partial-TG
  OOB witness.
* `exact_fit_never_partial_oob`: when `totalThreads ≤ bufElems`, no partial-TG OOB witness exists.
* `edgeTgActiveCount_lt_tpt`: non-divisible `dispatchThreads` always yields a strictly partial edge
  threadgroup (`0 < active < tpt`).
-/

namespace AIRLean.Symb.PartialTg

/-- Query describing a 1D dispatch grid, threadgroup size, buffer element count, and guard presence. -/
structure PartialTgQuery where
  /-- Number of threadgroups (when `isThreadgroups = true`) or total threads (when `false`). -/
  grid : Nat
  /-- Threads per threadgroup (`tpt`). -/
  tpt : Nat
  /-- Buffer capacity in elements (`N`). -/
  bufElems : Nat
  /-- True iff the kernel guards buffer accesses with `if (gid < bufElems)`. -/
  hasGuard : Bool
  /-- True for `dispatchThreadgroups(grid, tpt)`, false for `dispatchThreads(grid, tpt)`. -/
  isThreadgroups : Bool := true
  deriving Repr, DecidableEq, Inhabited

/-- Total active threads launched by the dispatch. -/
def PartialTgQuery.totalThreads (q : PartialTgQuery) : Nat :=
  if q.isThreadgroups then q.grid * q.tpt else q.grid

/-- Concrete thread witness reaching an unguarded out-of-bounds tail element. -/
structure PartialTgWitness where
  tgId : Nat
  tidInTg : Nat
  gid : Nat
  bufElems : Nat
  deriving Repr, DecidableEq, Inhabited

/-- Decidable symbolic witness generator for missing `if (gid < N)` partial-threadgroup tails. -/
def checkPartialTg (q : PartialTgQuery) : Option PartialTgWitness :=
  if q.hasGuard || q.tpt == 0 then
    none
  else
    let total := q.totalThreads
    if total > q.bufElems then
      let gid := q.bufElems
      some {
        tgId := gid / q.tpt
        tidInTg := gid % q.tpt
        gid := gid
        bufElems := q.bufElems
      }
    else
      none

/-- Active thread count in the final (edge) threadgroup under `dispatchThreads(gridThreads, tpt)`. -/
def edgeTgActiveCount (gridThreads tpt : Nat) : Nat :=
  if tpt == 0 || gridThreads == 0 then
    0
  else if gridThreads % tpt == 0 then
    tpt
  else
    gridThreads % tpt

/-- True iff `dispatchThreads(gridThreads, tpt)` creates a strictly partial edge threadgroup. -/
def hasPartialEdgeTg (gridThreads tpt : Nat) : Bool :=
  tpt > 0 && gridThreads % tpt != 0

/-! ## Proved Soundness Theorems -/

/-- Soundness of `checkPartialTg`: any returned witness is an active, unguarded thread with valid
threadgroup coordinates whose global thread ID is out of bounds (`gid ≥ bufElems`). -/
theorem partialTg_witness_oob (q : PartialTgQuery) (w : PartialTgWitness)
    (h : checkPartialTg q = some w) :
    q.hasGuard = false ∧
    q.tpt > 0 ∧
    w.tidInTg < q.tpt ∧
    w.gid = w.tgId * q.tpt + w.tidInTg ∧
    w.gid < q.totalThreads ∧
    w.gid ≥ q.bufElems ∧
    w.bufElems = q.bufElems := by
  unfold checkPartialTg at h
  split at h
  · cases h
  · rename_i hnot
    dsimp +zetaHave only at h
    split at h
    · rename_i hgt
      injection h with hw
      subst hw
      simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hnot
      rcases hnot with ⟨hng, htptNe⟩
      have hguard : q.hasGuard = false := by
        cases hg : q.hasGuard with
        | false => rfl
        | true => exact False.elim (hng hg)
      have htptPos : q.tpt > 0 := Nat.pos_of_ne_zero htptNe
      have hmodLt : q.bufElems % q.tpt < q.tpt := Nat.mod_lt q.bufElems htptPos
      have hdivMod : q.bufElems = q.bufElems / q.tpt * q.tpt + q.bufElems % q.tpt := by
        have hdm := Nat.div_add_mod q.bufElems q.tpt
        rw [Nat.mul_comm] at hdm
        exact hdm.symm
      exact ⟨hguard, htptPos, hmodLt, hdivMod, hgt, Nat.le_refl _, rfl⟩
    · cases h

/-- Zero-FP guard theorem: a kernel with `hasGuard = true` never produces a partial-TG OOB witness. -/
theorem guarded_never_partial_oob (q : PartialTgQuery) (hGuard : q.hasGuard = true) :
    checkPartialTg q = none := by
  unfold checkPartialTg
  simp [hGuard]

/-- Zero-FP exact-fit theorem: when total dispatched threads do not exceed `bufElems`,
no partial-TG OOB witness is reported. -/
theorem exact_fit_never_partial_oob (q : PartialTgQuery) (hFit : q.totalThreads ≤ q.bufElems) :
    checkPartialTg q = none := by
  unfold checkPartialTg
  split
  · rfl
  · dsimp +zetaHave only
    have hngt : ¬ (q.totalThreads > q.bufElems) := by omega
    simp [hngt]

/-- Non-divisible `dispatchThreads` strictly produces an edge threadgroup with `0 < active < tpt`. -/
theorem edgeTgActiveCount_lt_tpt (gridThreads tpt : Nat)
    (hPartial : hasPartialEdgeTg gridThreads tpt = true) :
    0 < edgeTgActiveCount gridThreads tpt ∧ edgeTgActiveCount gridThreads tpt < tpt := by
  unfold hasPartialEdgeTg at hPartial
  simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hPartial
  rcases hPartial with ⟨htptPos, hremNe⟩
  have hgNe : gridThreads ≠ 0 := by
    intro hz
    subst hz
    simp at hremNe
  unfold edgeTgActiveCount
  have ht0 : (tpt == 0) = false := by simp [Nat.ne_of_gt htptPos]
  have hg0 : (gridThreads == 0) = false := by simp [hgNe]
  have hr0 : (gridThreads % tpt == 0) = false := by simp [hremNe]
  simp only [ht0, hg0, Bool.or_self, Bool.false_eq_true, ↓reduceIte, hr0]
  exact ⟨Nat.pos_of_ne_zero hremNe, Nat.mod_lt gridThreads htptPos⟩

end AIRLean.Symb.PartialTg
