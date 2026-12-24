/-!
# SAGE-Style Generational Concolic Branch-Trace & Path-Prefix Negator (`Symb/Concolic.lean`)

Implements the pure-Lean core of SAGE (Godefroid, Levin, Molnar, NDSS 2008) generational whitebox
fuzzing for AIR GPU kernels:
* `BranchEvent`: records `(branchId, taken, guardId)` along a concrete execution trace.
* `BranchTrace := List BranchEvent`: ordered path condition observed from a concrete run.
* `negateTraceAt (trace : BranchTrace) (idx : Nat) : Option BranchTrace`: produces the negated
  path prefix `trace[0..idx-1] ++ [flip trace[idx]]` targeting unexplored branch `idx`.
* `genNegatedPrefixes (trace : BranchTrace) (bound : Nat)`: generational search generating all
  negated path prefixes at positions `bound ≤ idx < trace.length`.

## Headline Proved Theorems
* `negateTraceAt_spec`: for every `idx < trace.length`, `negateTraceAt trace idx = some neg`
  where `neg.length = idx + 1`, every prefix event `j < idx` is preserved identically, and event
  `idx` keeps the exact `branchId`/`guardId` while strictly flipping `taken` (`!trace[idx].taken`).
* `genNegatedPrefixes_sound`: every generated negated prefix corresponds to a valid
  `negateTraceAt trace idx` for some `bound ≤ idx < trace.length`.
-/

namespace AIRLean.Symb.Concolic

/-- One dynamic branch decision observed along a concrete execution path. -/
structure BranchEvent where
  branchId : Nat
  taken : Bool
  guardId : Nat
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Flip the taken polarity of a `BranchEvent` while preserving `branchId` and `guardId`. -/
def BranchEvent.flip (ev : BranchEvent) : BranchEvent :=
  { ev with taken := !ev.taken }

/-- Ordered path condition recorded during one concrete execution. -/
abbrev BranchTrace := List BranchEvent

/-- Generate the negated path prefix at 0-based branch index `idx`:
preserves `trace[0..idx-1]` identically and flips strictly the branch at `idx`.
Returns `none` if `idx ≥ trace.length`. -/
def negateTraceAt (trace : BranchTrace) (idx : Nat) : Option BranchTrace :=
  if h : idx < trace.length then
    some (trace.take idx ++ [trace[idx].flip])
  else
    none

/-- Generational search (SAGE algorithm): given a concrete trace and its depth `bound` (the index
at which the trace was itself generated), produce all negated path prefixes for
`bound ≤ idx < trace.length` paired with their generation index `idx`. -/
def genNegatedPrefixes (trace : BranchTrace) (bound : Nat := 0) : List (Nat × BranchTrace) :=
  go bound (trace.length - bound)
where
  go (idx : Nat) : Nat → List (Nat × BranchTrace)
    | 0 => []
    | rem + 1 =>
      match negateTraceAt trace idx with
      | some neg => (idx, neg) :: go (idx + 1) rem
      | none => go (idx + 1) rem

/-- Extract just the negated traces from `genNegatedPrefixes`. -/
def genNegatedTraces (trace : BranchTrace) (bound : Nat := 0) : List BranchTrace :=
  (genNegatedPrefixes trace bound).map Prod.snd

/-! ## Headline Proved Theorems -/

/-- **Theorem `negateTraceAt_spec`**: for EVERY `trace : BranchTrace` and EVERY index
`idx < trace.length`, `negateTraceAt trace idx` returns `some neg` such that:
1. `neg.length = idx + 1`,
2. **Prefix preservation**: for every `j < idx`, `neg[j] = trace[j]`,
3. **Single-branch negation**: at `idx`, `neg[idx].branchId = trace[idx].branchId`,
   `neg[idx].guardId = trace[idx].guardId`, and `neg[idx].taken = !trace[idx].taken`
   (in particular `neg[idx].taken ≠ trace[idx].taken`). -/
theorem negateTraceAt_spec (trace : BranchTrace) (idx : Nat) (hidx : idx < trace.length) :
    ∃ neg,
      negateTraceAt trace idx = some neg ∧
      ∃ (hlen : neg.length = idx + 1),
        (∀ j (hj : j < idx), neg[j]'(by omega) = trace[j]'(by omega)) ∧
        (neg[idx]'(by omega)).branchId = (trace[idx]'hidx).branchId ∧
        (neg[idx]'(by omega)).guardId = (trace[idx]'hidx).guardId ∧
        (neg[idx]'(by omega)).taken = !(trace[idx]'hidx).taken := by
  let neg := trace.take idx ++ [(trace[idx]'hidx).flip]
  have htakeLen : (trace.take idx).length = idx := by
    rw [List.length_take]
    omega
  have hnegLen : neg.length = idx + 1 := by
    simp [neg, htakeLen]
  refine ⟨neg, ?_, hnegLen, ?_, ?_, ?_, ?_⟩
  · unfold negateTraceAt
    simp [hidx, neg]
  · intro j hj
    have hjTake : j < (trace.take idx).length := by omega
    simp only [neg, List.getElem_append_left hjTake, List.getElem_take]
  · have hge : ¬ idx < (trace.take idx).length := by omega
    simp [neg, List.getElem_append_right (by omega : (trace.take idx).length ≤ idx),
          htakeLen, BranchEvent.flip]
  · have hge : ¬ idx < (trace.take idx).length := by omega
    simp [neg, List.getElem_append_right (by omega : (trace.take idx).length ≤ idx),
          htakeLen, BranchEvent.flip]
  · have hge : ¬ idx < (trace.take idx).length := by omega
    simp [neg, List.getElem_append_right (by omega : (trace.take idx).length ≤ idx),
          htakeLen, BranchEvent.flip]

/-- `negateTraceAt` returns `none` when `idx ≥ trace.length` (fail-closed out-of-range). -/
theorem negateTraceAt_none_of_ge (trace : BranchTrace) (idx : Nat) (hge : trace.length ≤ idx) :
    negateTraceAt trace idx = none := by
  unfold negateTraceAt
  have hnot : ¬ idx < trace.length := by omega
  simp [hnot]

private theorem genNegatedPrefixes_go_sound (trace : BranchTrace) :
    ∀ rem start entry,
      entry ∈ genNegatedPrefixes.go trace start rem →
      start ≤ entry.1 ∧ entry.1 < start + rem ∧ entry.1 < trace.length ∧
      negateTraceAt trace entry.1 = some entry.2 := by
  intro rem
  induction rem with
  | zero => intro _ _ h; simp [genNegatedPrefixes.go] at h
  | succ r ih =>
    intro start entry h
    unfold genNegatedPrefixes.go at h
    cases hneg : negateTraceAt trace start with
    | none =>
      simp only [hneg] at h
      obtain ⟨h1, h2, h3, h4⟩ := ih (start + 1) entry h
      exact ⟨by omega, by omega, h3, h4⟩
    | some neg =>
      simp only [hneg, List.mem_cons] at h
      rcases h with rfl | hrest
      · have hlt : start < trace.length := by
          by_cases hlt' : start < trace.length
          · exact hlt'
          · have hnone := negateTraceAt_none_of_ge trace start (by omega)
            rw [hnone] at hneg
            cases hneg
        exact ⟨Nat.le_refl _, by omega, hlt, hneg⟩
      · obtain ⟨h1, h2, h3, h4⟩ := ih (start + 1) entry hrest
        exact ⟨by omega, by omega, h3, h4⟩

/-- **Theorem `genNegatedPrefixes_sound`**: every `(idx, neg)` generated by
`genNegatedPrefixes trace bound` satisfies `bound ≤ idx < trace.length`,
`negateTraceAt trace idx = some neg`, and has all prefix-preservation & single-flip properties
from `negateTraceAt_spec`. -/
theorem genNegatedPrefixes_sound (trace : BranchTrace) (bound : Nat)
    (idx : Nat) (neg : BranchTrace)
    (hmem : (idx, neg) ∈ genNegatedPrefixes trace bound) :
    bound ≤ idx ∧ idx < trace.length ∧ negateTraceAt trace idx = some neg := by
  obtain ⟨h1, _, h3, h4⟩ := genNegatedPrefixes_go_sound trace (trace.length - bound) bound (idx, neg) hmem
  exact ⟨h1, h3, h4⟩

end AIRLean.Symb.Concolic
