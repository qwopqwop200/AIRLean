import Lean.Data.Json

/-!
# Deterministic Non-Termination Witness Checker (`DEFINITE` TDR / Watchdog Kills)

Certifies concrete infinite-loop witnesses via exact finite-state repetition (`checkNonTermWitnessB`,
`stateCycle_nonterminating`, `nonTermWitness_sound`).
-/

namespace AIRLean.Symb.NonTerm
open Lean (Json)

structure LiveState where
  pc : Nat
  liveRegs : List (Nat × UInt64)
  deriving Repr, DecidableEq, Inhabited

structure TraceStep where
  pre : LiveState
  post : LiveState
  hasExternalWrite : Bool := false
  readsVolatile : Bool := false
  deriving Repr, DecidableEq, Inhabited

structure NonTermWitness where
  kernel : String := ""
  entry : LiveState
  prefixSteps : List TraceStep
  cycleSteps : List TraceStep
  deriving Repr, DecidableEq, Inhabited

def checkChainB : LiveState → List TraceStep → LiveState → Bool
  | cur, [], target => cur == target
  | cur, st :: rest, target => (cur == st.pre) && checkChainB st.post rest target

def cycleSideEffectFreeB (steps : List TraceStep) : Bool :=
  steps.all fun st => !st.hasExternalWrite && !st.readsVolatile

def checkNonTermWitnessB (w : NonTermWitness) : Bool :=
  match w.cycleSteps with
  | [] => false
  | head :: _ =>
    checkChainB w.entry w.prefixSteps head.pre &&
    checkChainB head.pre w.cycleSteps head.pre &&
    cycleSideEffectFreeB w.cycleSteps

/-! ## Deterministic Machine Semantics & Soundness -/

def run (M : LiveState → Option LiveState) (s0 : LiveState) : Nat → Option LiveState
  | 0 => some s0
  | n + 1 => (run M s0 n).bind M

def Terminates (M : LiveState → Option LiveState) (s0 : LiveState) : Prop :=
  ∃ n : Nat, run M s0 n = none

theorem run_add (M : LiveState → Option LiveState) (s0 : LiveState) (a b : Nat) :
    run M s0 (a + b) = (run M s0 a).bind (fun s => run M s b) := by
  induction b with
  | zero => simp only [Nat.add_zero, run]; cases run M s0 a <;> rfl
  | succ b ih => rw [← Nat.add_assoc]; simp only [run, ih]; cases run M s0 a <;> rfl

theorem run_cycle_mul (M : LiveState → Option LiveState) (sc : LiveState) {k : Nat}
    (hcyc : run M sc k = some sc) : ∀ q : Nat, run M sc (q * k) = some sc
  | 0 => by simp [run]
  | q + 1 => by rw [Nat.add_mul, Nat.one_mul, run_add, run_cycle_mul M sc hcyc q]; exact hcyc

private theorem run_some_of_le (M : LiveState → Option LiveState) (s0 : LiveState) :
    ∀ {m n : Nat} {s : LiveState}, m ≤ n → run M s0 n = some s → (run M s0 m).isSome = true := by
  intro m n; induction n generalizing m with
  | zero => intro _ hle _; cases (show m = 0 by omega); rfl
  | succ n ih =>
    intro _ hle hrun
    if hEq : m = n + 1 then subst hEq; rw [hrun]; rfl
    else
      simp only [run] at hrun
      cases hprev : run M s0 n with
      | none => rw [hprev] at hrun; cases hrun
      | some _ => exact ih (by omega) hprev

theorem stateCycle_nonterminating (M : LiveState → Option LiveState) (s0 sc : LiveState)
    {p k : Nat} (hk : 0 < k) (hpref : run M s0 p = some sc) (hcyc : run M sc k = some sc) :
    (∀ n : Nat, (run M s0 n).isSome = true) ∧ ¬ Terminates M s0 := by
  have hall : ∀ n : Nat, (run M s0 n).isSome = true := fun n =>
    if hlt : n ≤ p then run_some_of_le M s0 hlt hpref
    else
      have hmod := Nat.div_add_mod (n - p) k
      have hmlt := Nat.mod_lt (n - p) hk
      have hle : n ≤ p + ((n - p) / k + 1) * k := by rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]; omega
      run_some_of_le M s0 hle (by rw [run_add, hpref]; exact run_cycle_mul M sc hcyc _)
  exact ⟨hall, fun ⟨n, hn⟩ => by have := hall n; rw [hn] at this; cases this⟩

private theorem checkChainB_run (M : LiveState → Option LiveState) :
    ∀ (steps : List TraceStep) (cur target : LiveState),
      checkChainB cur steps target = true → (∀ st ∈ steps, M st.pre = some st.post) →
      run M cur steps.length = some target
  | [], cur, target, hch, _ => by simp only [checkChainB, beq_iff_eq] at hch; subst hch; rfl
  | st :: rest, cur, target, hch, hM => by
    simp only [checkChainB, Bool.and_eq_true, beq_iff_eq] at hch; obtain ⟨rfl, hrest⟩ := hch
    rw [show (st :: rest).length = 1 + rest.length by simp; omega, run_add]
    simp only [run, Option.bind_some, hM st List.mem_cons_self]
    exact checkChainB_run M rest st.post target hrest fun x hx => hM x (List.mem_cons_of_mem _ hx)

private theorem checkChainB_step_at (M : LiveState → Option LiveState) :
    ∀ (steps : List TraceStep) (cur target : LiveState) (r : Nat) (hr : r < steps.length),
      checkChainB cur steps target = true → (∀ st ∈ steps, M st.pre = some st.post) →
      run M cur r = some (steps[r]'hr).pre
  | [], _, _, _, hr, _, _ => absurd hr (Nat.not_lt_zero _)
  | st :: rest, cur, target, r, hr, hch, hM => by
    simp only [checkChainB, Bool.and_eq_true, beq_iff_eq] at hch; obtain ⟨rfl, hrest⟩ := hch
    cases r with
    | zero => rfl
    | succ r' =>
      have h1 : run M st.pre (r' + 1) = run M st.post r' := by
        rw [show r' + 1 = 1 + r' by omega, run_add]; simp [run, hM st List.mem_cons_self]
      rw [h1]
      exact checkChainB_step_at M rest st.post target r' (by simp at hr; omega) hrest
        fun x hx => hM x (List.mem_cons_of_mem _ hx)

theorem nonTermWitness_sound (M : LiveState → Option LiveState) (w : NonTermWitness)
    (hw : checkNonTermWitnessB w = true)
    (hprefM : ∀ st ∈ w.prefixSteps, M st.pre = some st.post)
    (hcycM : ∀ st ∈ w.cycleSteps, M st.pre = some st.post) :
    ¬ Terminates M w.entry ∧
    ∀ n ≥ w.prefixSteps.length,
      ∃ st ∈ w.cycleSteps, run M w.entry n = some st.pre ∧
        st.hasExternalWrite = false ∧ st.readsVolatile = false := by
  unfold checkNonTermWitnessB at hw
  cases hcs : w.cycleSteps with
  | nil => rw [hcs] at hw; cases hw
  | cons head tail =>
    rw [hcs] at hw; simp only [Bool.and_eq_true] at hw; obtain ⟨⟨hprefCh, hcycCh⟩, hsef⟩ := hw
    have hcycM' : ∀ st ∈ head :: tail, M st.pre = some st.post := hcs ▸ hcycM
    have hprefRun := checkChainB_run M w.prefixSteps w.entry head.pre hprefCh hprefM
    have hcycRun := checkChainB_run M (head :: tail) head.pre head.pre hcycCh hcycM'
    have hkPos : 0 < (head :: tail).length := by simp
    refine ⟨(stateCycle_nonterminating M w.entry head.pre hkPos hprefRun hcycRun).2, fun n hn => ?_⟩
    let k := (head :: tail).length; let q := (n - w.prefixSteps.length) / k; let r := (n - w.prefixSteps.length) % k
    have hrLt : r < k := Nat.mod_lt _ hkPos
    have hdecomp : n = w.prefixSteps.length + (q * k + r) := by
      have := Nat.div_add_mod (n - w.prefixSteps.length) k; rw [Nat.mul_comm] at this; dsimp only [q, r]; omega
    have hrunN : run M w.entry n = some ((head :: tail)[r]'hrLt).pre := by
      rw [hdecomp, run_add, hprefRun, Option.bind_some, run_add, run_cycle_mul M head.pre hcycRun q, Option.bind_some]
      exact checkChainB_step_at M (head :: tail) head.pre head.pre r hrLt hcycCh hcycM'
    have hmem : (head :: tail)[r]'hrLt ∈ head :: tail := List.getElem_mem hrLt
    have hstSef := (List.all_eq_true.mp hsef) _ hmem
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hstSef
    exact ⟨_, hmem, hrunN, hstSef.1, hstSef.2⟩

/-! ## JSON Serialization -/

def LiveState.toJson (s : LiveState) : Json :=
  Json.mkObj [("pc", Json.num s.pc),
    ("live_regs", Json.arr (s.liveRegs.toArray.map fun (r, v) => Json.mkObj [("reg", Json.num r), ("val", Json.num v.toNat)]))]

def NonTermWitness.toJson (w : NonTermWitness) : Json :=
  Json.mkObj [("kernel", Json.str w.kernel), ("prefix_len", Json.num w.prefixSteps.length),
    ("cycle_len", Json.num w.cycleSteps.length), ("verified_definite", Json.bool (checkNonTermWitnessB w))]

end AIRLean.Symb.NonTerm
