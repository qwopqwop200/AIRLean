/-!
# Read-Only CFG Edge & Predicate-Distance Coverage Observer (`Sem/CovTrace.lean`)

Pure, read-only coverage and branch-distance observer with proved non-interference
(`covTrace_noninterfering`, `runObserved_noninterfering`, `covTrace_state_independent`).
-/

namespace AIRLean.Sem.CovTrace

structure CovEdge where
  fi : Nat
  src : Nat
  dst : Nat
  deriving Repr, BEq, DecidableEq, Inhabited

structure PredDist where
  fi : Nat
  blockIdx : Nat
  minTrueDist : Option Nat := none
  minFalseDist : Option Nat := none
  deriving Repr, BEq, DecidableEq, Inhabited

structure CovTrace where
  edges : List CovEdge := []
  predDists : List PredDist := []
  totalSteps : Nat := 0
  deriving Repr, BEq, DecidableEq, Inhabited

inductive CovEvent where
  | none
  | edge (fi src dst : Nat)
  | branchInt (fi blockIdx : Nat) (taken : Bool) (lhs rhs : Int)
  | branchFp32 (fi blockIdx : Nat) (taken : Bool) (lhsBits rhsBits : UInt32)
  deriving Repr, BEq, DecidableEq, Inhabited

def minOpt : Option Nat → Option Nat → Option Nat
  | none, y => y | x, none => x | some a, some b => some (Nat.min a b)

def intBranchDist (taken : Bool) (lhs rhs : Int) : Nat × Nat :=
  let diff := (lhs - rhs).natAbs + 1
  if taken then (0, diff) else (diff, 0)

def float32OrderKey (bits : UInt32) : Nat :=
  if (bits &&& 0x80000000) != 0 then (~~~bits).toNat else (bits ^^^ 0x80000000).toNat

def isNaN32 (bits : UInt32) : Bool :=
  ((bits >>> 23) &&& 0xff) == 0xff && (bits &&& 0x7fffff) != 0

def fp32BranchDist (taken : Bool) (lhsBits rhsBits : UInt32) : Nat × Nat :=
  let diff : Nat :=
    if isNaN32 lhsBits || isNaN32 rhsBits then 0xffffffff
    else let kl := float32OrderKey lhsBits; let kr := float32OrderKey rhsBits
         (if kl ≤ kr then kr - kl else kl - kr) + 1
  if taken then (0, diff) else (diff, 0)

def addEdge (edges : List CovEdge) (e : CovEdge) : List CovEdge :=
  if edges.contains e then edges else e :: edges

def updatePredDist (fi blockIdx tDist fDist : Nat) : List PredDist → List PredDist
  | [] => [{ fi, blockIdx, minTrueDist := some tDist, minFalseDist := some fDist }]
  | p :: rest =>
    if p.fi == fi && p.blockIdx == blockIdx then
      { p with minTrueDist := minOpt p.minTrueDist (some tDist)
               minFalseDist := minOpt p.minFalseDist (some fDist) } :: rest
    else p :: updatePredDist fi blockIdx tDist fDist rest

def recordEvent (cov : CovTrace) (ev : CovEvent) : CovTrace :=
  match ev with
  | .none => { cov with totalSteps := cov.totalSteps + 1 }
  | .edge fi src dst =>
    { cov with edges := addEdge cov.edges { fi, src, dst }, totalSteps := cov.totalSteps + 1 }
  | .branchInt fi blk taken lhs rhs =>
    let (td, fd) := intBranchDist taken lhs rhs
    { cov with predDists := updatePredDist fi blk td fd cov.predDists, totalSteps := cov.totalSteps + 1 }
  | .branchFp32 fi blk taken lhs rhs =>
    let (td, fd) := fp32BranchDist taken lhs rhs
    { cov with predDists := updatePredDist fi blk td fd cov.predDists, totalSteps := cov.totalSteps + 1 }

def stepObserved {S : Type} (step : S → S) (observe : S → CovEvent)
    (state : S × CovTrace) : S × CovTrace :=
  (step state.1, recordEvent state.2 (observe state.1))

def runUnobserved {S : Type} (step : S → S) : Nat → S → S
  | 0, s => s | n + 1, s => runUnobserved step n (step s)

def runObserved {S : Type} (step : S → S) (observe : S → CovEvent) :
    Nat → S × CovTrace → S × CovTrace
  | 0, st => st | n + 1, st => runObserved step observe n (stepObserved step observe st)

theorem covTrace_noninterfering {S : Type} (step : S → S) (observe : S → CovEvent)
    (s : S) (cov : CovTrace) : (stepObserved step observe (s, cov)).1 = step s := rfl

theorem runObserved_noninterfering {S : Type} (step : S → S) (observe : S → CovEvent)
    (n : Nat) (s : S) (cov : CovTrace) :
    (runObserved step observe n (s, cov)).1 = runUnobserved step n s := by
  induction n generalizing s cov with
  | zero => rfl
  | succ _ ih => simp only [runObserved, runUnobserved, stepObserved]; exact ih _ _

theorem covTrace_state_independent {S : Type} (step : S → S) (observe : S → CovEvent)
    (n : Nat) (s : S) (cov1 cov2 : CovTrace) :
    (runObserved step observe n (s, cov1)).1 = (runObserved step observe n (s, cov2)).1 := by
  rw [runObserved_noninterfering, runObserved_noninterfering]

end AIRLean.Sem.CovTrace
