/-!
# Certified Parametric Scalar Evolution (`Prove/ScalarEvol.lean`)

Pure-Lean 4 parametric Scalar Evolution (SCEV) for GPU affine induction variables and
grid-stride loops (`for (uint i = tid; i < N; i += gridDim)`), enabling closed-form evaluation
and wrap-freedom proofs over symbolic parameters `N`, `gridDim`, and `tid`.

## Main Definitions
* `ScevExpr`: `const c | symVar id | addRec head init step`
* `evalRec`: iterative recurrence stepping `k` times
* `evalAt`: closed-form evaluation `init + k * step`
* `checkGridStrideNoWrapB`: decidable wrap-freedom check for `w`-bit unsigned counters
* `gridStrideTripCount`: exact symbolic trip count `⌈max(0, N - tid) / gridDim⌉`

## Headline Proved Theorems
* `scev_closedForm_eq`
* `scev_gridStride_noWrap_sound`
* `scev_tail_bound_sound`
-/

namespace AIRLean.Prove.ScalarEvol

/-- Symbolic parameter valuation mapping parameter IDs (e.g. `N`, `gridDim`, `tid`) to `Nat`. -/
abbrev SymEnv := Nat → Nat

/-- Parametric Scalar Evolution expression (affine add-recurrences over symbolic parameters). -/
inductive ScevExpr where
  | const (c : Nat)
  | symVar (id : Nat)
  | addRec (head : Nat) (init : ScevExpr) (step : ScevExpr)
  deriving Repr, BEq, DecidableEq, Inhabited

/-- True iff `e` is loop-invariant (contains no `addRec` recurrence). -/
def ScevExpr.isInvariant : ScevExpr → Bool
  | .const _ => true
  | .symVar _ => true
  | .addRec _ _ _ => false

/-- Evaluate a loop-invariant SCEV expression in symbolic environment `env`. -/
def evalBase (env : SymEnv) : ScevExpr → Nat
  | .const c => c
  | .symVar id => env id
  | .addRec _ init _ => evalBase env init

/-- Iterative stepping semantics of an affine add-recurrence at iteration `k`:
`step 0 = init`, `step (k + 1) = step k + stride`. -/
def evalAddRecIter (init step : Nat) : Nat → Nat
  | 0 => init
  | k + 1 => evalAddRecIter init step k + step

/-- Iterative recurrence semantics of `ScevExpr` at iteration `k` (structurally terminating). -/
def evalRec (env : SymEnv) : ScevExpr → Nat → Nat
  | .const c, _ => c
  | .symVar id, _ => env id
  | .addRec _ init step, k => evalAddRecIter (evalRec env init k) (evalRec env step k) k

/-- Closed-form evaluation `evalAt env e k` computing `init + k * step` directly in O(1). -/
def evalAt (env : SymEnv) : ScevExpr → Nat → Nat
  | .const c, _ => c
  | .symVar id, _ => env id
  | .addRec _ init step, k => evalAt env init k + k * evalAt env step k

private theorem evalAddRecIter_eq (init step : Nat) :
    ∀ k, evalAddRecIter init step k = init + k * step
  | 0 => by simp [evalAddRecIter]
  | k + 1 => by
    simp only [evalAddRecIter, evalAddRecIter_eq init step k]
    rw [Nat.add_mul, Nat.one_mul]
    omega

/-- **Theorem `scev_closedForm_eq`**: for EVERY `ScevExpr`, EVERY symbolic environment `env`,
and EVERY iteration `k`, iterative recurrence evaluation `evalRec env e k` equals the O(1)
closed-form evaluation `evalAt env e k` (and for `addRec head init step`, equals
`evalAt env init k + k * evalAt env step k`). -/
theorem scev_closedForm_eq (env : SymEnv) (e : ScevExpr) (k : Nat) :
    evalRec env e k = evalAt env e k := by
  induction e with
  | const c => rfl
  | symVar id => rfl
  | addRec head init step ihInit ihStep =>
    simp only [evalRec, evalAt, ihInit, ihStep, evalAddRecIter_eq]

/-- Corollary for a top-level affine recurrence with loop-invariant `init` and `step`:
`evalAt env (.addRec head init step) k = evalBase env init + k * evalBase env step`. -/
theorem scev_invariant_addRec_eq (env : SymEnv) (head : Nat) (init step : ScevExpr)
    (hi : init.isInvariant = true) (hs : step.isInvariant = true) (k : Nat) :
    evalAt env (.addRec head init step) k = evalBase env init + k * evalBase env step := by
  cases init <;> cases step <;> simp [ScevExpr.isInvariant, evalAt, evalBase] at hi hs ⊢

/-! ## Grid-Stride Loop Wrap-Freedom & Symbolic Trip Counts -/

/-- Decidable wrap-freedom certificate for a `w`-bit unsigned grid-stride loop
`for (u_w i = tid; i < N; i += gridDim)` with upper bounds `N ≤ nBound`, `gridDim ≤ gridDimBound`.
Requires `nBound + gridDimBound < 2 ^ bitWidth` (and `0 < bitWidth`). -/
def checkGridStrideNoWrapB (nBound gridDimBound bitWidth : Nat) : Bool :=
  decide (0 < bitWidth ∧ nBound + gridDimBound < 2 ^ bitWidth)

/-- **Theorem `scev_gridStride_noWrap_sound`**: if `checkGridStrideNoWrapB nBound gridDimBound w = true`,
then for ALL symbolic `N ≤ nBound`, `gridDim ≤ gridDimBound`, `tid`, and iteration `k`:
whenever the loop guard `tid + k * gridDim < N` holds, the next induction value
`tid + (k + 1) * gridDim` strictly fits in `w` unsigned bits (`< 2 ^ w`) and modular `BitVec w`
addition equals exact mathematical addition (zero wraparound). -/
theorem scev_gridStride_noWrap_sound (nBound gridDimBound bitWidth : Nat)
    (h : checkGridStrideNoWrapB nBound gridDimBound bitWidth = true)
    (N gridDim tid k : Nat)
    (hN : N ≤ nBound) (hG : gridDim ≤ gridDimBound)
    (hguard : tid + k * gridDim < N) :
    tid + (k + 1) * gridDim < 2 ^ bitWidth ∧
    (BitVec.ofNat bitWidth (tid + k * gridDim) + BitVec.ofNat bitWidth gridDim).toNat =
      tid + (k + 1) * gridDim := by
  unfold checkGridStrideNoWrapB at h
  simp only [decide_eq_true_eq] at h
  have hstep : tid + (k + 1) * gridDim = (tid + k * gridDim) + gridDim := by
    rw [Nat.add_mul, Nat.one_mul]
    omega
  have hlt : tid + (k + 1) * gridDim < 2 ^ bitWidth := by omega
  have hcurLt : tid + k * gridDim < 2 ^ bitWidth := by omega
  have hgdLt : gridDim < 2 ^ bitWidth := by omega
  refine ⟨hlt, ?_⟩
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt hcurLt, Nat.mod_eq_of_lt hgdLt]
  rw [← hstep, Nat.mod_eq_of_lt hlt]

/-- Exact symbolic trip count of grid-stride loop `for (i = tid; i < N; i += gridDim)`. -/
def gridStrideTripCount (tid gridDim N : Nat) : Nat :=
  if gridDim == 0 then 0
  else if tid < N then (N - tid + gridDim - 1) / gridDim
  else 0

/-- **Theorem `scev_tail_bound_sound`**: for ANY `gridDim > 0`, `tid`, and `N`,
let `T = gridStrideTripCount tid gridDim N`:
1. Every active iteration `k < T` satisfies the tail guard `tid + k * gridDim < N`.
2. At exit iteration `k = T`, the loop has exited (`N ≤ tid + T * gridDim`). -/
theorem scev_tail_bound_sound (tid gridDim N : Nat) (hgd : 0 < gridDim) :
    let T := gridStrideTripCount tid gridDim N
    (∀ k < T, tid + k * gridDim < N) ∧ N ≤ tid + T * gridDim := by
  intro T
  have hgdNe : (gridDim == 0) = false := beq_false_of_ne (by omega)
  by_cases hlt : tid < N
  · have hTeq : T = (N - tid + gridDim - 1) / gridDim := by
      simp only [T, gridStrideTripCount, hgdNe, Bool.false_eq_true, ↓reduceIte, hlt]
    constructor
    · intro k hk
      rw [hTeq] at hk
      have hk1 : k + 1 ≤ (N - tid + gridDim - 1) / gridDim := hk
      have hmul : (k + 1) * gridDim ≤ ((N - tid + gridDim - 1) / gridDim) * gridDim :=
        Nat.mul_le_mul_right gridDim hk1
      have hdiv : ((N - tid + gridDim - 1) / gridDim) * gridDim ≤ N - tid + gridDim - 1 := by
        rw [Nat.mul_comm]
        exact Nat.mul_div_le (N - tid + gridDim - 1) gridDim
      have hdist : (k + 1) * gridDim = k * gridDim + gridDim := by
        rw [Nat.add_mul, Nat.one_mul]
      omega
    · rw [hTeq]
      have hmod := Nat.div_add_mod (N - tid + gridDim - 1) gridDim
      have hrem : (N - tid + gridDim - 1) % gridDim < gridDim := Nat.mod_lt _ hgd
      rw [Nat.mul_comm] at hmod
      omega
  · have hTeq : T = 0 := by
      simp only [T, gridStrideTripCount, hgdNe, Bool.false_eq_true, ↓reduceIte, hlt]
    constructor
    · intro k hk; rw [hTeq] at hk; omega
    · rw [hTeq]; omega

/-- Connect `ScevExpr.addRec` directly with `scev_tail_bound_sound` for symbolic grid-stride loops. -/
theorem scev_gridStride_evalAt_inBounds (env : SymEnv) (head tidId gdId nId : Nat)
    (hgd : 0 < env gdId) (k : Nat)
    (hk : k < gridStrideTripCount (env tidId) (env gdId) (env nId)) :
    evalAt env (.addRec head (.symVar tidId) (.symVar gdId)) k < env nId := by
  simpa [evalAt] using (scev_tail_bound_sound (env tidId) (env gdId) (env nId) hgd).1 k hk

end AIRLean.Prove.ScalarEvol
