/-!
# SAGE-Style Generational Concolic Branch-Trace & Path-Prefix Negator (`Symb/Concolic.lean`)

Pure-Lean generational whitebox fuzzing primitives (`negateTraceAt`, `genNegatedPrefixes`) with
prefix-preservation and single-branch-negation proofs (`negateTraceAt_spec`,
`negateTraceAt_none_of_ge`, `genNegatedPrefixes_sound`).
-/

namespace AIRLean.Symb.Concolic

structure BranchEvent where
  branchId : Nat
  taken : Bool
  guardId : Nat
  deriving Repr, BEq, DecidableEq, Inhabited

def BranchEvent.flip (ev : BranchEvent) : BranchEvent := { ev with taken := !ev.taken }

abbrev BranchTrace := List BranchEvent

def negateTraceAt (trace : BranchTrace) (idx : Nat) : Option BranchTrace :=
  if h : idx < trace.length then some (trace.take idx ++ [trace[idx].flip]) else none

def genNegatedPrefixes (trace : BranchTrace) (bound : Nat := 0) : List (Nat × BranchTrace) :=
  go bound (trace.length - bound)
where
  go (idx : Nat) : Nat → List (Nat × BranchTrace)
    | 0 => []
    | rem + 1 => match negateTraceAt trace idx with
      | some neg => (idx, neg) :: go (idx + 1) rem
      | none => go (idx + 1) rem

/-! ## Headline Proved Theorems -/

theorem negateTraceAt_spec (trace : BranchTrace) (idx : Nat) (hidx : idx < trace.length) :
    ∃ neg, negateTraceAt trace idx = some neg ∧ ∃ (hlen : neg.length = idx + 1),
      (∀ j (hj : j < idx), neg[j]'(by omega) = trace[j]'(by omega)) ∧
      (neg[idx]'(by omega)).branchId = (trace[idx]'hidx).branchId ∧
      (neg[idx]'(by omega)).guardId = (trace[idx]'hidx).guardId ∧
      (neg[idx]'(by omega)).taken = !(trace[idx]'hidx).taken := by
  let neg := trace.take idx ++ [(trace[idx]'hidx).flip]
  have htake : (trace.take idx).length = idx := by rw [List.length_take]; omega
  have hlast : neg[idx]'(by simp [neg, htake]) = (trace[idx]'hidx).flip := by
    simp [neg, List.getElem_append_right (by omega : (trace.take idx).length ≤ idx), htake]
  refine ⟨neg, by simp [negateTraceAt, hidx, neg], by simp [neg, htake], fun j hj => by
    simp only [neg, List.getElem_append_left (by omega : j < (trace.take idx).length), List.getElem_take],
    by rw [hlast]; rfl, by rw [hlast]; rfl, by rw [hlast]; rfl⟩

theorem negateTraceAt_none_of_ge (trace : BranchTrace) (idx : Nat) (hge : trace.length ≤ idx) :
    negateTraceAt trace idx = none := by
  simp [negateTraceAt, show ¬idx < trace.length by omega]

private theorem genNegatedPrefixes_go_sound (trace : BranchTrace) :
    ∀ rem start entry, entry ∈ genNegatedPrefixes.go trace start rem →
      start ≤ entry.1 ∧ entry.1 < start + rem ∧ entry.1 < trace.length ∧
      negateTraceAt trace entry.1 = some entry.2
  | 0, _, _, h => by simp [genNegatedPrefixes.go] at h
  | r + 1, start, entry, h => by
    unfold genNegatedPrefixes.go at h
    cases hneg : negateTraceAt trace start with
    | none =>
      simp only [hneg] at h
      obtain ⟨h1, h2, h3, h4⟩ := genNegatedPrefixes_go_sound trace r (start + 1) entry h
      exact ⟨by omega, by omega, h3, h4⟩
    | some neg =>
      simp only [hneg, List.mem_cons] at h
      rcases h with rfl | hrest
      · have hlt : start < trace.length := Classical.byContradiction fun hge => by
          rw [negateTraceAt_none_of_ge trace start (by omega)] at hneg; cases hneg
        exact ⟨Nat.le_refl _, by omega, hlt, hneg⟩
      · obtain ⟨h1, h2, h3, h4⟩ := genNegatedPrefixes_go_sound trace r (start + 1) entry hrest
        exact ⟨by omega, by omega, h3, h4⟩

theorem genNegatedPrefixes_sound (trace : BranchTrace) (bound idx : Nat) (neg : BranchTrace)
    (hmem : (idx, neg) ∈ genNegatedPrefixes trace bound) :
    bound ≤ idx ∧ idx < trace.length ∧ negateTraceAt trace idx = some neg := by
  obtain ⟨h1, _, h3, h4⟩ := genNegatedPrefixes_go_sound trace (trace.length - bound) bound (idx, neg) hmem
  exact ⟨h1, h3, h4⟩

end AIRLean.Symb.Concolic
