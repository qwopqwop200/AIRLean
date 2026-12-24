import Lean.Data.Json
import AIRLean.Prove.UniversalSafety

/-!
# Certified Pure-Exit & Hierarchical Nested-Loop Execution-Budget Prover

Anti-WindowServer-Hang admission gate proving two properties over a kernel's hierarchical loop tree:

1. **Pure-Exit Slice Check (`ExitSlice.isPure`, `LoopTree.pureExitsB`)**:
   Rejects any loop back-edge whose exit condition slice reads mutable shared memory (`device` or
   `threadgroup`), performs an atomic RMW, or invokes an external/opaque call (blocking
   Deathray-style spin loops that wait on external memory mutation). Only pure arithmetic and
   reads of thread-private or immutable `constant` memory are accepted.
2. **Hierarchical Loop-Tree Step Budget (`LoopTree.stepBudget`, `checkExecBudgetB`)**:
   Computes the certified worst-case instruction/step budget `W_total` over nested loops
   (`sum` for sequential composition, `max` for conditionals, `mul` for nested loops using
   `UniversalSafety.LoopMeasureCert.maxSteps`) and checks `W_total ≤ maxBudget`.

## Headline Theorems
* `execBudget_pureExit_noSpin` -- passing `checkExecBudgetB` proves NO loop in the tree reads
  `device`/`threadgroup` memory or executes atomics in its exit slice (`NoSpinExit tree`).
* `execBudget_step_bound_sound` -- passing `checkExecBudgetB tree maxBudget` proves EVERY valid
  execution of `tree` completes in at most `tree.stepBudget` steps and at most `maxBudget` steps
  (lifting `UniversalSafety.checkLoopTerminatesB_sound` inductively across the loop tree).

All definitions are total (0 `partial def`, 0 `sorry`, standard 3 axioms only).
-/

namespace AIRLean.Prove.ExecBudget

open Lean (Json)
open AIRLean.Prove.UniversalSafety

/-- Address space of a memory read appearing in a loop exit slice. -/
inductive MemSpace where
  | thread
  | constant
  | device
  | threadgroup
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Operations permitted/forbidden in a loop exit condition's backward data slice. -/
inductive ExitSliceOp where
  | pureArith
  | readMem (sp : MemSpace)
  | atomicRmw (sp : MemSpace)
  | externalCall
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Backward data slice of a loop's exit condition. -/
structure ExitSlice where
  loopName : String := ""
  ops      : List ExitSliceOp := []
  deriving Repr, BEq, DecidableEq, Inhabited

/-- An exit-slice op is pure iff it does NOT read `device` or `threadgroup` memory, does NOT
perform an atomic RMW, and does NOT invoke an opaque external call. -/
def ExitSliceOp.isPure : ExitSliceOp → Bool
  | .pureArith => true
  | .readMem .thread => true
  | .readMem .constant => true
  | .readMem .device => false
  | .readMem .threadgroup => false
  | .atomicRmw _ => false
  | .externalCall => false

/-- An `ExitSlice` is pure iff every op in its backward slice is pure. -/
def ExitSlice.isPure (s : ExitSlice) : Bool :=
  s.ops.all ExitSliceOp.isPure

/-- Hierarchical structured loop tree of a kernel. -/
inductive LoopTree where
  | leaf (bodyOps : Nat)
  | seq (a b : LoopTree)
  | branch (a b : LoopTree)
  | loop (cert : LoopMeasureCert) (exitSlice : ExitSlice) (body : LoopTree)
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Certified hierarchical worst-case step budget `W_total`:
* `leaf n` => `n`
* `seq a b` => `a.stepBudget + b.stepBudget` (`sum` for sequential)
* `branch a b` => `max a.stepBudget b.stepBudget`
* `loop cert _ body` => `1 + cert.maxSteps * (1 + body.stepBudget)` (`mul` for nested loops,
  charging 1 step for the final exit check and `1 + body.stepBudget` per iteration). -/
def LoopTree.stepBudget : LoopTree → Nat
  | .leaf n => n
  | .seq a b => a.stepBudget + b.stepBudget
  | .branch a b => Nat.max a.stepBudget b.stepBudget
  | .loop cert _ body => 1 + cert.maxSteps * (1 + body.stepBudget)

/-- Check that every loop in `tree` has a pure exit slice (no device/threadgroup reads or atomics). -/
def LoopTree.pureExitsB : LoopTree → Bool
  | .leaf _ => true
  | .seq a b => a.pureExitsB && b.pureExitsB
  | .branch a b => a.pureExitsB && b.pureExitsB
  | .loop _ slice body => slice.isPure && body.pureExitsB

/-- Check that every loop in `tree` passes `UniversalSafety.checkLoopTerminatesB`. -/
def LoopTree.measuresOkB : LoopTree → Bool
  | .leaf _ => true
  | .seq a b => a.measuresOkB && b.measuresOkB
  | .branch a b => a.measuresOkB && b.measuresOkB
  | .loop cert _ body => checkLoopTerminatesB cert && body.measuresOkB

/-- **Unified Execution-Budget Admission Gate**:
verifies pure loop exits, well-founded loop termination measures, and `tree.stepBudget ≤ maxBudget`. -/
def checkExecBudgetB (tree : LoopTree) (maxBudget : Nat) : Bool :=
  tree.pureExitsB && tree.measuresOkB && decide (tree.stepBudget ≤ maxBudget)

/-! ## Semantic Properties and Soundness Proofs -/

/-- Semantic no-spin-exit predicate: NO loop anywhere in `tree` has a `device` read,
`threadgroup` read, atomic RMW, or external call in its exit slice. -/
def NoSpinExit : LoopTree → Prop
  | .leaf _ => True
  | .seq a b => NoSpinExit a ∧ NoSpinExit b
  | .branch a b => NoSpinExit a ∧ NoSpinExit b
  | .loop _ slice body =>
      (∀ op ∈ slice.ops,
        op ≠ .readMem .device ∧
        op ≠ .readMem .threadgroup ∧
        (∀ sp, op ≠ .atomicRmw sp) ∧
        op ≠ .externalCall) ∧
      NoSpinExit body

private theorem pureExitsB_implies_noSpinExit :
    ∀ tree : LoopTree, tree.pureExitsB = true → NoSpinExit tree
  | .leaf _, _ => trivial
  | .seq a b, h => by
    simp only [LoopTree.pureExitsB, Bool.and_eq_true] at h
    exact ⟨pureExitsB_implies_noSpinExit a h.1, pureExitsB_implies_noSpinExit b h.2⟩
  | .branch a b, h => by
    simp only [LoopTree.pureExitsB, Bool.and_eq_true] at h
    exact ⟨pureExitsB_implies_noSpinExit a h.1, pureExitsB_implies_noSpinExit b h.2⟩
  | .loop _ slice body, h => by
    simp only [LoopTree.pureExitsB, ExitSlice.isPure, Bool.and_eq_true, List.all_eq_true] at h
    refine ⟨?_, pureExitsB_implies_noSpinExit body h.2⟩
    intro op hop
    have hp := h.1 op hop
    cases op with
    | pureArith =>
      exact ⟨(fun h' => by cases h'), (fun h' => by cases h'),
        (fun _ h' => by cases h'), (fun h' => by cases h')⟩
    | readMem sp =>
      cases sp with
      | thread =>
        exact ⟨(fun h' => by cases h'), (fun h' => by cases h'),
          (fun _ h' => by cases h'), (fun h' => by cases h')⟩
      | constant =>
        exact ⟨(fun h' => by cases h'), (fun h' => by cases h'),
          (fun _ h' => by cases h'), (fun h' => by cases h')⟩
      | device => simp [ExitSliceOp.isPure] at hp
      | threadgroup => simp [ExitSliceOp.isPure] at hp
    | atomicRmw _ => simp [ExitSliceOp.isPure] at hp
    | externalCall => simp [ExitSliceOp.isPure] at hp

/-- **Headline Theorem 1 (`execBudget_pureExit_noSpin`)**: if `checkExecBudgetB tree maxBudget = true`,
then NO loop anywhere in `tree` depends on `device` memory, `threadgroup` memory, atomics, or
external calls in its exit slice. -/
theorem execBudget_pureExit_noSpin (tree : LoopTree) (maxBudget : Nat)
    (h : checkExecBudgetB tree maxBudget = true) :
    NoSpinExit tree := by
  unfold checkExecBudgetB at h
  simp only [Bool.and_eq_true] at h
  exact pureExitsB_implies_noSpinExit tree h.1.1

/-- Sum of `bodySteps j + 1` for `j < k`. -/
def sumIterSteps (bodySteps : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => sumIterSteps bodySteps k + (1 + bodySteps k)

private theorem sumIterSteps_le (bodySteps : Nat → Nat) (B : Nat) :
    ∀ k, (∀ j < k, bodySteps j ≤ B) → sumIterSteps bodySteps k ≤ k * (1 + B)
  | 0, _ => by simp [sumIterSteps]
  | k + 1, h => by
    have ih := sumIterSteps_le bodySteps B k (fun j hj => h j (Nat.lt_succ_of_lt hj))
    have hk := h k (Nat.lt_succ_self k)
    simp only [sumIterSteps]
    rw [Nat.add_mul, Nat.one_mul]
    omega

/-- Big-step execution step-count relation for `LoopTree`: `ExecSteps tree s` holds when a concrete
execution of `tree` takes `s` steps, with every loop following a valid induction trace
`trace : Nat → Int` that stops at the first exited iteration `k`. -/
inductive ExecSteps : LoopTree → Nat → Prop where
  | leaf {n s : Nat} (hle : s ≤ n) : ExecSteps (.leaf n) s
  | seq {a b : LoopTree} {s1 s2 : Nat}
      (ha : ExecSteps a s1) (hb : ExecSteps b s2) :
      ExecSteps (.seq a b) (s1 + s2)
  | branchL {a b : LoopTree} {s : Nat} (ha : ExecSteps a s) :
      ExecSteps (.branch a b) s
  | branchR {a b : LoopTree} {s : Nat} (hb : ExecSteps b s) :
      ExecSteps (.branch a b) s
  | loop {cert : LoopMeasureCert} {slice : ExitSlice} {body : LoopTree}
      (trace : Nat → Int) (k : Nat) (bodySteps : Nat → Nat)
      (hinit : cert.validInit (trace 0))
      (hsteps : ∀ j, ¬ cert.exited (trace j) → cert.validStep (trace j) (trace (j + 1)))
      (hnotExit : ∀ j < k, ¬ cert.exited (trace j))
      (hexit : cert.exited (trace k))
      (hbody : ∀ j < k, ExecSteps body (bodySteps j)) :
      ExecSteps (.loop cert slice body) (1 + sumIterSteps bodySteps k)

private theorem execSteps_le_budget :
    ∀ {tree : LoopTree} {s : Nat},
      tree.measuresOkB = true → ExecSteps tree s → s ≤ tree.stepBudget
  | .leaf n, s, _, hex => by
    cases hex with
    | leaf hle => exact hle
  | .seq a b, _, hm, hex => by
    simp only [LoopTree.measuresOkB, Bool.and_eq_true] at hm
    cases hex with
    | seq ha hb =>
      have h1 := execSteps_le_budget hm.1 ha
      have h2 := execSteps_le_budget hm.2 hb
      simp only [LoopTree.stepBudget]
      omega
  | .branch a b, _, hm, hex => by
    simp only [LoopTree.measuresOkB, Bool.and_eq_true] at hm
    cases hex with
    | branchL ha =>
      have h1 := execSteps_le_budget hm.1 ha
      simp only [LoopTree.stepBudget]
      exact Nat.le_trans h1 (Nat.le_max_left _ _)
    | branchR hb =>
      have h2 := execSteps_le_budget hm.2 hb
      simp only [LoopTree.stepBudget]
      exact Nat.le_trans h2 (Nat.le_max_right _ _)
  | .loop cert slice body, _, hm, hex => by
    simp only [LoopTree.measuresOkB, Bool.and_eq_true] at hm
    cases hex with
    | loop trace k bodySteps hinit hsteps hnotExit _ hbody =>
      obtain ⟨k0, hk0Le, hk0Exit⟩ := checkLoopTerminatesB_sound cert hm.1 trace hinit hsteps
      have hkLe : k ≤ cert.maxSteps := by
        by_cases hlt : k0 < k
        · exact absurd hk0Exit (hnotExit k0 hlt)
        · omega
      have hbodyBound : ∀ j < k, bodySteps j ≤ body.stepBudget :=
        fun j hj => execSteps_le_budget hm.2 (hbody j hj)
      have hsum := sumIterSteps_le bodySteps body.stepBudget k hbodyBound
      have hmul : k * (1 + body.stepBudget) ≤ cert.maxSteps * (1 + body.stepBudget) :=
        Nat.mul_le_mul_right (1 + body.stepBudget) hkLe
      simp only [LoopTree.stepBudget]
      omega

/-- **Headline Theorem 2 (`execBudget_step_bound_sound`)**: if `checkExecBudgetB tree maxBudget = true`,
then EVERY valid execution of `tree` completes in at most `tree.stepBudget` steps AND at most
`maxBudget` steps (certified anti-WindowServer-hang step bound). -/
theorem execBudget_step_bound_sound (tree : LoopTree) (maxBudget : Nat)
    (h : checkExecBudgetB tree maxBudget = true) :
    ∀ s, ExecSteps tree s → s ≤ tree.stepBudget ∧ s ≤ maxBudget := by
  unfold checkExecBudgetB at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  intro s hex
  have hle := execSteps_le_budget h.1.2 hex
  exact ⟨hle, Nat.le_trans hle h.2⟩

/-! ## JSON Serialization -/

def ExitSliceOp.toString : ExitSliceOp → String
  | .pureArith => "pure_arith"
  | .readMem .thread => "read_thread"
  | .readMem .constant => "read_constant"
  | .readMem .device => "read_device"
  | .readMem .threadgroup => "read_threadgroup"
  | .atomicRmw .thread => "atomic_thread"
  | .atomicRmw .constant => "atomic_constant"
  | .atomicRmw .device => "atomic_device"
  | .atomicRmw .threadgroup => "atomic_threadgroup"
  | .externalCall => "external_call"

def LoopTree.toJson (tree : LoopTree) (maxBudget : Nat) : Json :=
  Json.mkObj [
    ("step_budget", Json.num tree.stepBudget),
    ("max_budget", Json.num maxBudget),
    ("pure_exits", Json.bool tree.pureExitsB),
    ("measures_ok", Json.bool tree.measuresOkB),
    ("admitted", Json.bool (checkExecBudgetB tree maxBudget))
  ]

end AIRLean.Prove.ExecBudget
