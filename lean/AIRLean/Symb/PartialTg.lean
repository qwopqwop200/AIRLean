/-!
# Symbolic Partial-Threadgroup & Missing `if (gid < N)` Tail Witness Checker

Pure-Lean witness generator and soundness proofs for partial-threadgroup tail OOB bugs
(`partialTg_witness_oob`, `guarded_never_partial_oob`, `exact_fit_never_partial_oob`,
`edgeTgActiveCount_lt_tpt`).
-/

namespace AIRLean.Symb.PartialTg

structure PartialTgQuery where
  grid : Nat
  tpt : Nat
  bufElems : Nat
  hasGuard : Bool
  isThreadgroups : Bool := true
  deriving Repr, DecidableEq, Inhabited

def PartialTgQuery.totalThreads (q : PartialTgQuery) : Nat :=
  if q.isThreadgroups then q.grid * q.tpt else q.grid

structure PartialTgWitness where
  tgId : Nat
  tidInTg : Nat
  gid : Nat
  bufElems : Nat
  deriving Repr, DecidableEq, Inhabited

def checkPartialTg (q : PartialTgQuery) : Option PartialTgWitness :=
  if q.hasGuard || q.tpt == 0 then none
  else if q.totalThreads > q.bufElems then
    let gid := q.bufElems
    some { tgId := gid / q.tpt, tidInTg := gid % q.tpt, gid, bufElems := q.bufElems }
  else none

def edgeTgActiveCount (gridThreads tpt : Nat) : Nat :=
  if tpt == 0 || gridThreads == 0 then 0
  else if gridThreads % tpt == 0 then tpt else gridThreads % tpt

def hasPartialEdgeTg (gridThreads tpt : Nat) : Bool :=
  tpt > 0 && gridThreads % tpt != 0

/-! ## Proved Soundness Theorems -/

theorem partialTg_witness_oob (q : PartialTgQuery) (w : PartialTgWitness)
    (h : checkPartialTg q = some w) :
    q.hasGuard = false ∧ q.tpt > 0 ∧ w.tidInTg < q.tpt ∧
    w.gid = w.tgId * q.tpt + w.tidInTg ∧ w.gid < q.totalThreads ∧
    w.gid ≥ q.bufElems ∧ w.bufElems = q.bufElems := by
  unfold checkPartialTg at h
  split at h
  · cases h
  · rename_i hnot; split at h
    · rename_i hgt; cases h
      simp only [Bool.or_eq_true, beq_iff_eq, not_or, Bool.not_eq_true] at hnot
      have htptPos : q.tpt > 0 := Nat.pos_of_ne_zero hnot.2
      have hdm := Nat.div_add_mod q.bufElems q.tpt; rw [Nat.mul_comm] at hdm
      exact ⟨hnot.1, htptPos, Nat.mod_lt q.bufElems htptPos, hdm.symm, hgt, Nat.le_refl _, rfl⟩
    · cases h

theorem guarded_never_partial_oob (q : PartialTgQuery) (hGuard : q.hasGuard = true) :
    checkPartialTg q = none := by
  simp [checkPartialTg, hGuard]

theorem exact_fit_never_partial_oob (q : PartialTgQuery) (hFit : q.totalThreads ≤ q.bufElems) :
    checkPartialTg q = none := by
  unfold checkPartialTg; split
  · rfl
  · simp [show ¬(q.totalThreads > q.bufElems) by omega]

theorem edgeTgActiveCount_lt_tpt (gridThreads tpt : Nat)
    (hPartial : hasPartialEdgeTg gridThreads tpt = true) :
    0 < edgeTgActiveCount gridThreads tpt ∧ edgeTgActiveCount gridThreads tpt < tpt := by
  unfold hasPartialEdgeTg at hPartial
  simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hPartial
  obtain ⟨htptPos, hremNe⟩ := hPartial
  have hgNe : gridThreads ≠ 0 := fun hz => by subst hz; simp at hremNe
  unfold edgeTgActiveCount
  simp only [beq_eq_false_iff_ne.2 (Nat.ne_of_gt htptPos), beq_eq_false_iff_ne.2 hgNe,
    beq_eq_false_iff_ne.2 hremNe, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
  exact ⟨Nat.pos_of_ne_zero hremNe, Nat.mod_lt gridThreads htptPos⟩

end AIRLean.Symb.PartialTg
