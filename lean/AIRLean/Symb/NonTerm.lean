import Lean.Data.Json

/-!
# Deterministic Non-Termination Witness Checker (`DEFINITE` TDR / Watchdog Kills)

Certifies concrete infinite-loop witnesses via exact finite-state repetition:
a concrete prefix from `entry` reaching a loop state `s_c = (pc, liveRegs)` followed by a non-empty
cycle returning to the exact same `s_c` with **zero external side effects** (`hasExternalWrite = false`)
and **zero volatile reads** (`readsVolatile = false`).

Because a deterministic state machine with zero volatile inputs and zero external writes repeats
every transition from `s_c` identically forever, a verified witness is a mathematical proof of
non-termination (certifying a `DEFINITE` TDR / GPU Watchdog kill with zero false positives).

## Headline Theorems
* `stateCycle_nonterminating` -- if a deterministic machine reaches `s_c` in `p` steps and returns
  to `s_c` in `k > 0` steps, then it NEVER terminates (`∀ n, (run M s0 n).isSome = true`).
* `nonTermWitness_sound` -- if `checkNonTermWitnessB w = true` and deterministic machine `M`
  matches `w`'s prefix and cycle transitions, then `¬ Terminates M w.entry` AND every step
  `n ≥ w.prefixSteps.length` stays inside the certified cycle with zero external side effects.

All definitions are total (0 `partial def`, 0 `sorry`, standard 3 axioms only).
-/

namespace AIRLean.Symb.NonTerm

open Lean (Json)

/-- Exact finite-state snapshot `(pc, liveRegs)` of a single thread at a program point. -/
structure LiveState where
  pc       : Nat
  liveRegs : List (Nat × UInt64)
  deriving Repr, DecidableEq, Inhabited

/-- One concrete transition in a non-termination witness trace. -/
structure TraceStep where
  pre              : LiveState
  post             : LiveState
  hasExternalWrite : Bool := false
  readsVolatile    : Bool := false
  deriving Repr, DecidableEq, Inhabited

/-- Concrete finite-state repetition certificate:
* `entry`: initial thread state
* `prefixSteps`: finite path from `entry` to the cycle head `s_c`
* `cycleSteps`: non-empty side-effect-free closed loop from `s_c` back to `s_c`. -/
structure NonTermWitness where
  kernel      : String := ""
  entry       : LiveState
  prefixSteps : List TraceStep
  cycleSteps  : List TraceStep
  deriving Repr, DecidableEq, Inhabited

/-- Check that a list of transitions forms a contiguous chain from `start` to `target`. -/
def checkChainB : LiveState → List TraceStep → LiveState → Bool
  | cur, [], target => cur == target
  | cur, st :: rest, target => (cur == st.pre) && checkChainB st.post rest target

/-- Check that every step in a cycle has zero external writes and zero volatile reads. -/
def cycleSideEffectFreeB (steps : List TraceStep) : Bool :=
  steps.all fun st => !st.hasExternalWrite && !st.readsVolatile

/-- **Executable Non-Termination Witness Checker**:
verifies that:
1. `w.cycleSteps` is non-empty, with head state `s_c = w.cycleSteps.head!.pre`,
2. `w.prefixSteps` chains `w.entry` to `s_c`,
3. `w.cycleSteps` chains `s_c` back to `s_c`,
4. Every step in `w.cycleSteps` has zero external writes and zero volatile reads. -/
def checkNonTermWitnessB (w : NonTermWitness) : Bool :=
  match w.cycleSteps with
  | [] => false
  | head :: _ =>
    let sc := head.pre
    checkChainB w.entry w.prefixSteps sc &&
    checkChainB sc w.cycleSteps sc &&
    cycleSideEffectFreeB w.cycleSteps

/-! ## Deterministic Machine Semantics & Soundness Proofs -/

/-- Run a deterministic partial transition function `M : LiveState → Option LiveState` (`none` =
terminated / returned) for `n` steps from `s0`. -/
def run (M : LiveState → Option LiveState) (s0 : LiveState) : Nat → Option LiveState
  | 0 => some s0
  | n + 1 => (run M s0 n).bind M

/-- `M` terminates from `s0` iff it reaches `none` in finitely many steps. -/
def Terminates (M : LiveState → Option LiveState) (s0 : LiveState) : Prop :=
  ∃ n : Nat, run M s0 n = none

theorem run_add (M : LiveState → Option LiveState) (s0 : LiveState) (a b : Nat) :
    run M s0 (a + b) = (run M s0 a).bind (fun s => run M s b) := by
  induction b with
  | zero =>
    simp only [Nat.add_zero, run]
    cases run M s0 a <;> rfl
  | succ b ih =>
    rw [← Nat.add_assoc]
    simp only [run, ih]
    cases run M s0 a with
    | none => rfl
    | some s => rfl

theorem run_cycle_mul (M : LiveState → Option LiveState) (sc : LiveState) {k : Nat}
    (hcyc : run M sc k = some sc) :
    ∀ q : Nat, run M sc (q * k) = some sc
  | 0 => by simp [run]
  | q + 1 => by
    have hmul : (q + 1) * k = q * k + k := by rw [Nat.add_mul, Nat.one_mul]
    rw [hmul, run_add, run_cycle_mul M sc hcyc q]
    exact hcyc

private theorem run_some_of_le (M : LiveState → Option LiveState) (s0 : LiveState) :
    ∀ {m n : Nat} {s : LiveState}, m ≤ n → run M s0 n = some s → (run M s0 m).isSome = true := by
  intro m n
  induction n generalizing m with
  | zero =>
    intro s hle _
    have hm0 : m = 0 := by omega
    subst hm0; rfl
  | succ n ih =>
    intro s hle hrun
    by_cases hEq : m = n + 1
    · subst hEq; rw [hrun]; rfl
    · have hle' : m ≤ n := by omega
      simp only [run] at hrun
      cases hprev : run M s0 n with
      | none => rw [hprev] at hrun; cases hrun
      | some sp => exact ih hle' hprev

/-- **Headline Theorem 1 (`stateCycle_nonterminating`)**: if deterministic machine `M` reaches
state `sc` in `p` steps from `s0` and returns to `sc` in `k > 0` steps, then `M` NEVER terminates
from `s0` (`¬ Terminates M s0`, and `(run M s0 n).isSome = true` for ALL `n : Nat`). -/
theorem stateCycle_nonterminating (M : LiveState → Option LiveState) (s0 sc : LiveState)
    {p k : Nat} (hk : 0 < k)
    (hpref : run M s0 p = some sc)
    (hcyc : run M sc k = some sc) :
    (∀ n : Nat, (run M s0 n).isSome = true) ∧ ¬ Terminates M s0 := by
  have hall : ∀ n : Nat, (run M s0 n).isSome = true := by
    intro n
    by_cases hlt : n ≤ p
    · exact run_some_of_le M s0 hlt hpref
    · have hle : n ≤ p + ((n - p) / k + 1) * k := by
        have hmod := Nat.div_add_mod (n - p) k
        have hmlt := Nat.mod_lt (n - p) hk
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]
        omega
      have hreach : run M s0 (p + ((n - p) / k + 1) * k) = some sc := by
        rw [run_add, hpref]
        exact run_cycle_mul M sc hcyc ((n - p) / k + 1)
      exact run_some_of_le M s0 hle hreach
  refine ⟨hall, ?_⟩
  rintro ⟨n, hnone⟩
  have hs := hall n
  rw [hnone] at hs
  cases hs

private theorem checkChainB_run (M : LiveState → Option LiveState) :
    ∀ (steps : List TraceStep) (cur target : LiveState),
      checkChainB cur steps target = true →
      (∀ st ∈ steps, M st.pre = some st.post) →
      run M cur steps.length = some target
  | [], cur, target, hch, _ => by
    simp only [checkChainB, beq_iff_eq] at hch
    subst hch
    rfl
  | st :: rest, cur, target, hch, hM => by
    simp only [checkChainB, Bool.and_eq_true, beq_iff_eq] at hch
    obtain ⟨rfl, hrest⟩ := hch
    have hstep0 : M st.pre = some st.post := hM st List.mem_cons_self
    have hrestRun := checkChainB_run M rest st.post target hrest
      (fun x hx => hM x (List.mem_cons_of_mem _ hx))
    have hlen : (st :: rest).length = 1 + rest.length := by simp; omega
    rw [hlen, run_add]
    simp only [run, Option.bind_some, hstep0]
    exact hrestRun

private theorem checkChainB_step_at (M : LiveState → Option LiveState) :
    ∀ (steps : List TraceStep) (cur target : LiveState) (r : Nat) (hr : r < steps.length),
      checkChainB cur steps target = true →
      (∀ st ∈ steps, M st.pre = some st.post) →
      run M cur r = some (steps[r]'hr).pre
  | [], _, _, _, hr, _, _ => absurd hr (Nat.not_lt_zero _)
  | st :: rest, cur, target, r, hr, hch, hM => by
    simp only [checkChainB, Bool.and_eq_true, beq_iff_eq] at hch
    obtain ⟨rfl, hrest⟩ := hch
    cases r with
    | zero => rfl
    | succ r' =>
      have hr' : r' < rest.length := by simp at hr; omega
      have hstep0 : M st.pre = some st.post := hM st List.mem_cons_self
      have hrec := checkChainB_step_at M rest st.post target r' hr' hrest
        (fun x hx => hM x (List.mem_cons_of_mem _ hx))
      have hadd : r' + 1 = 1 + r' := by omega
      calc run M st.pre (r' + 1)
          = run M st.pre (1 + r') := congrArg (run M st.pre) hadd
        _ = (run M st.pre 1).bind (fun s => run M s r') := run_add M st.pre 1 r'
        _ = run M st.post r' := by simp [run, hstep0]
        _ = some (rest[r']'hr').pre := hrec
        _ = some ((st :: rest)[r' + 1]'hr).pre := rfl

/-- **Headline Theorem 2 (`nonTermWitness_sound`)**: if `checkNonTermWitnessB w = true` and
deterministic machine `M` agrees with every step in `w.prefixSteps` and `w.cycleSteps`, then:
1. `¬ Terminates M w.entry` (certified infinite execution — `DEFINITE` TDR / Watchdog kill),
2. Every step `n ≥ w.prefixSteps.length` is in a state `st.pre` of `w.cycleSteps` with
   `st.hasExternalWrite = false ∧ st.readsVolatile = false`. -/
theorem nonTermWitness_sound (M : LiveState → Option LiveState) (w : NonTermWitness)
    (hw : checkNonTermWitnessB w = true)
    (hprefM : ∀ st ∈ w.prefixSteps, M st.pre = some st.post)
    (hcycM : ∀ st ∈ w.cycleSteps, M st.pre = some st.post) :
    ¬ Terminates M w.entry ∧
    ∀ n ≥ w.prefixSteps.length,
      ∃ st ∈ w.cycleSteps,
        run M w.entry n = some st.pre ∧
        st.hasExternalWrite = false ∧
        st.readsVolatile = false := by
  unfold checkNonTermWitnessB at hw
  cases hcs : w.cycleSteps with
  | nil => rw [hcs] at hw; cases hw
  | cons head tail =>
    rw [hcs] at hw
    simp only [Bool.and_eq_true] at hw
    obtain ⟨⟨hprefCh, hcycCh⟩, hsef⟩ := hw
    have hcycM' : ∀ st ∈ head :: tail, M st.pre = some st.post := by
      rw [← hcs]; exact hcycM
    have hprefRun : run M w.entry w.prefixSteps.length = some head.pre :=
      checkChainB_run M w.prefixSteps w.entry head.pre hprefCh hprefM
    have hcycRun : run M head.pre (head :: tail).length = some head.pre :=
      checkChainB_run M (head :: tail) head.pre head.pre hcycCh hcycM'
    have hkPos : 0 < (head :: tail).length := by simp
    have ⟨_, hnt⟩ := stateCycle_nonterminating M w.entry head.pre hkPos hprefRun hcycRun
    refine ⟨hnt, ?_⟩
    intro n hn
    have hrLt : (n - w.prefixSteps.length) % (head :: tail).length < (head :: tail).length :=
      Nat.mod_lt (n - w.prefixSteps.length) hkPos
    have hdecomp : n = w.prefixSteps.length +
        (((n - w.prefixSteps.length) / (head :: tail).length) * (head :: tail).length +
          (n - w.prefixSteps.length) % (head :: tail).length) := by
      have hdiv := Nat.div_add_mod (n - w.prefixSteps.length) (head :: tail).length
      rw [Nat.mul_comm] at hdiv
      omega
    have hrunN : run M w.entry n =
        some ((head :: tail)[(n - w.prefixSteps.length) % (head :: tail).length]'hrLt).pre := by
      calc run M w.entry n
          = run M w.entry (w.prefixSteps.length +
              (((n - w.prefixSteps.length) / (head :: tail).length) * (head :: tail).length +
                (n - w.prefixSteps.length) % (head :: tail).length)) :=
            congrArg (run M w.entry) hdecomp
        _ = (run M w.entry w.prefixSteps.length).bind (fun s =>
              run M s (((n - w.prefixSteps.length) / (head :: tail).length) * (head :: tail).length +
                (n - w.prefixSteps.length) % (head :: tail).length)) :=
            run_add M w.entry _ _
        _ = run M head.pre
              (((n - w.prefixSteps.length) / (head :: tail).length) * (head :: tail).length +
                (n - w.prefixSteps.length) % (head :: tail).length) := by
            rw [hprefRun]; rfl
        _ = (run M head.pre (((n - w.prefixSteps.length) / (head :: tail).length) * (head :: tail).length)).bind
              (fun s => run M s ((n - w.prefixSteps.length) % (head :: tail).length)) :=
            run_add M head.pre _ _
        _ = run M head.pre ((n - w.prefixSteps.length) % (head :: tail).length) := by
            rw [run_cycle_mul M head.pre hcycRun]; rfl
        _ = some ((head :: tail)[(n - w.prefixSteps.length) % (head :: tail).length]'hrLt).pre :=
            checkChainB_step_at M (head :: tail) head.pre head.pre
              ((n - w.prefixSteps.length) % (head :: tail).length) hrLt hcycCh hcycM'
    have hmem : (head :: tail)[(n - w.prefixSteps.length) % (head :: tail).length]'hrLt ∈ head :: tail :=
      List.getElem_mem hrLt
    unfold cycleSideEffectFreeB at hsef
    have hstSef := (List.all_eq_true.mp hsef) _ hmem
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hstSef
    exact ⟨_, hmem, hrunN, hstSef.1, hstSef.2⟩

/-! ## JSON Serialization -/

def LiveState.toJson (s : LiveState) : Json :=
  Json.mkObj [
    ("pc", Json.num s.pc),
    ("live_regs", Json.arr (s.liveRegs.toArray.map fun (r, v) =>
      Json.mkObj [("reg", Json.num r), ("val", Json.num v.toNat)]))
  ]

def NonTermWitness.toJson (w : NonTermWitness) : Json :=
  Json.mkObj [
    ("kernel", Json.str w.kernel),
    ("prefix_len", Json.num w.prefixSteps.length),
    ("cycle_len", Json.num w.cycleSteps.length),
    ("verified_definite", Json.bool (checkNonTermWitnessB w))
  ]

end AIRLean.Symb.NonTerm
