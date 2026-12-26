/-! Certified parametric Scalar Evolution (`ScalarEvol`) & grid-stride wrap-freedom proofs. -/

namespace AIRLean.Prove.ScalarEvol

abbrev SymEnv := Nat → Nat

inductive ScevExpr where
  | const (c : Nat)
  | symVar (id : Nat)
  | addRec (head : Nat) (init : ScevExpr) (step : ScevExpr)
  deriving Repr, BEq, DecidableEq, Inhabited

def ScevExpr.isInvariant : ScevExpr → Bool
  | .const _ | .symVar _ => true
  | .addRec _ _ _ => false

def evalBase (env : SymEnv) : ScevExpr → Nat
  | .const c => c
  | .symVar id => env id
  | .addRec _ init _ => evalBase env init

def evalAddRecIter (init step : Nat) : Nat → Nat
  | 0 => init
  | k + 1 => evalAddRecIter init step k + step

def evalRec (env : SymEnv) : ScevExpr → Nat → Nat
  | .const c, _ => c
  | .symVar id, _ => env id
  | .addRec _ init step, k => evalAddRecIter (evalRec env init k) (evalRec env step k) k

def evalAt (env : SymEnv) : ScevExpr → Nat → Nat
  | .const c, _ => c
  | .symVar id, _ => env id
  | .addRec _ init step, k => evalAt env init k + k * evalAt env step k

private theorem evalAddRecIter_eq (init step : Nat) : ∀ k, evalAddRecIter init step k = init + k * step
  | 0 => by simp [evalAddRecIter]
  | k + 1 => by simp only [evalAddRecIter, evalAddRecIter_eq init step k]; rw [Nat.add_mul, Nat.one_mul]; omega

theorem scev_closedForm_eq (env : SymEnv) (e : ScevExpr) (k : Nat) : evalRec env e k = evalAt env e k := by
  induction e with
  | const _ | symVar _ => rfl
  | addRec _ _ _ ihInit ihStep => simp only [evalRec, evalAt, ihInit, ihStep, evalAddRecIter_eq]

theorem scev_invariant_addRec_eq (env : SymEnv) (head : Nat) (init step : ScevExpr)
    (hi : init.isInvariant = true) (hs : step.isInvariant = true) (k : Nat) :
    evalAt env (.addRec head init step) k = evalBase env init + k * evalBase env step := by
  cases init <;> cases step <;> simp [ScevExpr.isInvariant, evalAt, evalBase] at hi hs ⊢

def checkGridStrideNoWrapB (nBound gridDimBound bitWidth : Nat) : Bool :=
  decide (0 < bitWidth ∧ nBound + gridDimBound < 2 ^ bitWidth)

theorem scev_gridStride_noWrap_sound (nBound gridDimBound bitWidth : Nat)
    (h : checkGridStrideNoWrapB nBound gridDimBound bitWidth = true) (N gridDim tid k : Nat)
    (hN : N ≤ nBound) (hG : gridDim ≤ gridDimBound) (hguard : tid + k * gridDim < N) :
    tid + (k + 1) * gridDim < 2 ^ bitWidth ∧
    (BitVec.ofNat bitWidth (tid + k * gridDim) + BitVec.ofNat bitWidth gridDim).toNat = tid + (k + 1) * gridDim := by
  simp only [checkGridStrideNoWrapB, decide_eq_true_eq] at h
  have hstep : tid + (k + 1) * gridDim = (tid + k * gridDim) + gridDim := by rw [Nat.add_mul, Nat.one_mul]; omega
  have hlt : tid + (k + 1) * gridDim < 2 ^ bitWidth := by omega
  refine ⟨hlt, ?_⟩
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : tid + k * gridDim < 2 ^ bitWidth),
    Nat.mod_eq_of_lt (by omega : gridDim < 2 ^ bitWidth), ← hstep, Nat.mod_eq_of_lt hlt]

def gridStrideTripCount (tid gridDim N : Nat) : Nat :=
  if gridDim == 0 then 0 else if tid < N then (N - tid + gridDim - 1) / gridDim else 0

theorem scev_tail_bound_sound (tid gridDim N : Nat) (hgd : 0 < gridDim) :
    let T := gridStrideTripCount tid gridDim N
    (∀ k < T, tid + k * gridDim < N) ∧ N ≤ tid + T * gridDim := by
  dsimp only [gridStrideTripCount]
  simp only [beq_false_of_ne (by omega : gridDim ≠ 0), Bool.false_eq_true, ↓reduceIte]
  split
  · have hdiv := Nat.mul_div_le (N - tid + gridDim - 1) gridDim
    have hmod := Nat.div_add_mod (N - tid + gridDim - 1) gridDim
    have := Nat.mod_lt (N - tid + gridDim - 1) hgd
    rw [Nat.mul_comm] at hdiv hmod
    refine ⟨fun k hk => ?_, by omega⟩
    have hmul := Nat.mul_le_mul_right gridDim hk; rw [Nat.succ_mul] at hmul; omega
  · exact ⟨fun _ hk => by omega, by omega⟩

theorem scev_gridStride_evalAt_inBounds (env : SymEnv) (head tidId gdId nId : Nat) (hgd : 0 < env gdId)
    (k : Nat) (hk : k < gridStrideTripCount (env tidId) (env gdId) (env nId)) :
    evalAt env (.addRec head (.symVar tidId) (.symVar gdId)) k < env nId := by
  simpa [evalAt] using (scev_tail_bound_sound (env tidId) (env gdId) (env nId) hgd).1 k hk

end AIRLean.Prove.ScalarEvol
