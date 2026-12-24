/-!
# Read-Only CFG Edge & Predicate-Distance Coverage Observer (`Sem/CovTrace.lean`)

Provides a pure, read-only coverage and branch-distance observer designed to accompany AIR
evaluation for coverage-guided fuzzing and concolic prioritization without ever altering evaluator
state or verdicts:
* CFG edge set `(fi, src, dst)` (`CovEdge`), deduplicated deterministically.
* Per-branch integer and IEEE floating-point predicate-distance tracking (`PredDist`:
  `minTrueDist`, `minFalseDist`).
* Generic product observer `stepObserved` / `runObserved` with machine-checked non-interference
  theorems (`covTrace_noninterfering`, `runObserved_noninterfering`).

All definitions are total (zero `partial def`, zero `sorry`, standard 3 axioms only).
-/

namespace AIRLean.Sem.CovTrace

/-- A directed CFG edge `(fnIdx, srcBlock, dstBlock)` observed during execution. -/
structure CovEdge where
  fi : Nat
  src : Nat
  dst : Nat
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Minimum observed branch distances to flip a branch to `true` (`minTrueDist`) and to `false`
(`minFalseDist`) at branch site `(fi, blockIdx)`. Distance `0` means that outcome was actually
observed. -/
structure PredDist where
  fi : Nat
  blockIdx : Nat
  minTrueDist : Option Nat := none
  minFalseDist : Option Nat := none
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Read-only coverage observation state. -/
structure CovTrace where
  edges : List CovEdge := []
  predDists : List PredDist := []
  totalSteps : Nat := 0
  deriving Repr, BEq, DecidableEq, Inhabited

/-- An observation event emitted alongside an evaluation step (pure telemetry). -/
inductive CovEvent where
  | none
  | edge (fi src dst : Nat)
  | branchInt (fi blockIdx : Nat) (taken : Bool) (lhs rhs : Int)
  | branchFp32 (fi blockIdx : Nat) (taken : Bool) (lhsBits rhsBits : UInt32)
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Combine two optional minimum distances (`min`). -/
def minOpt : Option Nat → Option Nat → Option Nat
  | none, y => y
  | x, none => x
  | some a, some b => some (Nat.min a b)

/-- Integer branch distance to make a comparison flip:
* `trueDist`: `0` if `taken = true`, else `|lhs - rhs| + 1` (minimum distance to reach true).
* `falseDist`: `0` if `taken = false`, else `|lhs - rhs| + 1`. -/
def intBranchDist (taken : Bool) (lhs rhs : Int) : Nat × Nat :=
  let diff : Nat := (lhs - rhs).natAbs + 1
  if taken then (0, diff) else (diff, 0)

/-- Map IEEE-754 `float32` bit pattern to a monotone unsigned order key (`UInt32 → Nat`) so that
ordered finite floats satisfy `a < b → float32OrderKey a < float32OrderKey b`. -/
def float32OrderKey (bits : UInt32) : Nat :=
  let signBit : UInt32 := bits &&& 0x80000000
  if signBit != 0 then
    (~~~bits).toNat
  else
    (bits ^^^ 0x80000000).toNat

/-- IEEE-754 `float32` NaN predicate (exponent all 1s, non-zero mantissa). -/
def isNaN32 (bits : UInt32) : Bool :=
  let exp := (bits >>> 23) &&& 0xff
  let frac := bits &&& 0x7fffff
  exp == 0xff && frac != 0

/-- Total, NaN-safe floating-point predicate distance `(trueDist, falseDist)` using order-preserving
IEEE bit distance (returns maximal penalty `0xffffffff` when either operand is NaN). -/
def fp32BranchDist (taken : Bool) (lhsBits rhsBits : UInt32) : Nat × Nat :=
  let diff : Nat :=
    if isNaN32 lhsBits || isNaN32 rhsBits then 0xffffffff
    else
      let kl := float32OrderKey lhsBits
      let kr := float32OrderKey rhsBits
      (if kl ≤ kr then kr - kl else kl - kr) + 1
  if taken then (0, diff) else (diff, 0)

/-- Insert a `CovEdge` into `edges` if not already present. -/
def addEdge (edges : List CovEdge) (e : CovEdge) : List CovEdge :=
  if edges.contains e then edges else e :: edges

/-- Update or insert a `PredDist` entry at `(fi, blockIdx)` with observed `(tDist, fDist)`. -/
def updatePredDist (fi blockIdx tDist fDist : Nat) : List PredDist → List PredDist
  | [] => [{ fi := fi, blockIdx := blockIdx, minTrueDist := some tDist, minFalseDist := some fDist }]
  | p :: rest =>
    if p.fi == fi && p.blockIdx == blockIdx then
      { p with
        minTrueDist := minOpt p.minTrueDist (some tDist)
        minFalseDist := minOpt p.minFalseDist (some fDist) } :: rest
    else
      p :: updatePredDist fi blockIdx tDist fDist rest

/-- Pure update of `CovTrace` upon observing a `CovEvent`. -/
def recordEvent (cov : CovTrace) (ev : CovEvent) : CovTrace :=
  match ev with
  | .none => { cov with totalSteps := cov.totalSteps + 1 }
  | .edge fi src dst =>
    { cov with
      edges := addEdge cov.edges { fi := fi, src := src, dst := dst }
      totalSteps := cov.totalSteps + 1 }
  | .branchInt fi blk taken lhs rhs =>
    let (td, fd) := intBranchDist taken lhs rhs
    { cov with
      predDists := updatePredDist fi blk td fd cov.predDists
      totalSteps := cov.totalSteps + 1 }
  | .branchFp32 fi blk taken lhs rhs =>
    let (td, fd) := fp32BranchDist taken lhs rhs
    { cov with
      predDists := updatePredDist fi blk td fd cov.predDists
      totalSteps := cov.totalSteps + 1 }

/-- Lookup `PredDist` for `(fi, blockIdx)`. -/
def CovTrace.getPredDist (cov : CovTrace) (fi blockIdx : Nat) : Option PredDist :=
  cov.predDists.find? (fun p => p.fi == fi && p.blockIdx == blockIdx)

/-! ## Read-Only Non-Interfering Observer Wrapper -/

/-- Run one step of evaluator `step : S → S` accompanied by a pure read-only event extractor
`observe : S → CovEvent` updating `CovTrace`. -/
def stepObserved {S : Type} (step : S → S) (observe : S → CovEvent)
    (state : S × CovTrace) : S × CovTrace :=
  (step state.1, recordEvent state.2 (observe state.1))

/-- Run `n` steps of an unobserved evaluator `step : S → S`. -/
def runUnobserved {S : Type} (step : S → S) : Nat → S → S
  | 0, s => s
  | n + 1, s => runUnobserved step n (step s)

/-- Run `n` steps of the observed evaluator `stepObserved step observe`. -/
def runObserved {S : Type} (step : S → S) (observe : S → CovEvent) :
    Nat → S × CovTrace → S × CovTrace
  | 0, st => st
  | n + 1, st => runObserved step observe n (stepObserved step observe st)

/-! ## Headline Non-Interference Theorems -/

/-- **Theorem `covTrace_noninterfering`**: single-step evaluation under the read-only `CovTrace`
observer produces the EXACT same evaluator state as unobserved execution, for ALL initial
`CovTrace` values `cov1, cov2`. -/
theorem covTrace_noninterfering {S : Type} (step : S → S) (observe : S → CovEvent)
    (s : S) (cov : CovTrace) :
    (stepObserved step observe (s, cov)).1 = step s := rfl

/-- **Theorem `runObserved_noninterfering`**: multi-step (`n`-step) execution under the read-only
`CovTrace` observer produces the EXACT same final evaluator state as `runUnobserved`, independent
of `observe` and `cov`. -/
theorem runObserved_noninterfering {S : Type} (step : S → S) (observe : S → CovEvent)
    (n : Nat) (s : S) (cov : CovTrace) :
    (runObserved step observe n (s, cov)).1 = runUnobserved step n s := by
  induction n generalizing s cov with
  | zero => rfl
  | succ k ih =>
    simp only [runObserved, runUnobserved, stepObserved]
    exact ih (step s) (recordEvent cov (observe s))

/-- Corollary: `covTrace` cannot distinguish or perturb evaluator state across arbitrary initial
traces `cov1` and `cov2`. -/
theorem covTrace_state_independent {S : Type} (step : S → S) (observe : S → CovEvent)
    (n : Nat) (s : S) (cov1 cov2 : CovTrace) :
    (runObserved step observe n (s, cov1)).1 = (runObserved step observe n (s, cov2)).1 := by
  rw [runObserved_noninterfering, runObserved_noninterfering]

end AIRLean.Sem.CovTrace
