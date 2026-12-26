import Lean.Data.Json

/-!
# Runtime Barrier Uniformity & Divergent-Barrier Witness Definitions (`Check/BarUniformDefs.lean`)

Executable types, static uniformity certificate checker (`checkBarUniformCertB`), concrete
divergent-barrier witness checker (`checkDivergentBarrierWitnessB`), and tier classifier
(`classifyBarUniform`), decoupled from proofs in `AIRLean.Check.BarUniform`.
-/

namespace AIRLean.Check.BarUniform

open Lean (Json)

/-- Synchronization scope for barrier uniformity tracking. -/
inductive UniformScope where | simdgroup | threadgroup
  deriving Repr, DecidableEq, Inhabited

/-- Finding tier: static uniformity failure is strictly `suspect`; only a verified witness is `definite`. -/
inductive BarTier where | safe | suspect | definite
  deriving Repr, DecidableEq, Inhabited

/-- Block metadata for loop-carried barrier uniformity verification. -/
structure CfgBlockSpec where
  id           : Nat
  succs        : List Nat := []
  isLoopHeader : Bool := false
  condUniform  : Bool := true
  joinBlock?   : Option Nat := none
  barriers     : List Nat := []
  deriving Repr, DecidableEq, Inhabited

/-- CFG with scope and entry block for barrier uniformity certification. -/
structure BarUniformCfg where
  scope  : UniformScope := .threadgroup
  entry  : Nat := 0
  blocks : Array CfgBlockSpec
  deriving Repr, DecidableEq, Inhabited

/-- Executable verifier for an inductive loop-carried uniformity certificate `blockUniform`. -/
def checkBarUniformCertB (cfg : BarUniformCfg) (blockUniform : Array Bool) : Bool :=
  let n := cfg.blocks.size
  (blockUniform.size == n) && decide (cfg.entry < n) && blockUniform.getD cfg.entry false &&
  (List.range n).all fun u =>
    let blk := cfg.blocks[u]!
    if blockUniform[u]! then
      if blk.condUniform then blk.succs.all fun v => decide (v < n) && blockUniform.getD v false
      else match blk.joinBlock? with
        | none => false
        | some j => decide (j < n) && blockUniform.getD j false &&
            blk.succs.all fun v => decide (v < n) && (v == j || !blockUniform.getD v false)
    else blk.barriers.isEmpty && blk.succs.all fun v => decide (v < n)

/-- Concatenate all barrier sites executed along a block path `path`. -/
def barriersOnPath (cfg : BarUniformCfg) (path : List Nat) : List Nat :=
  path.flatMap fun id => (cfg.blocks[id]?).map (·.barriers) |>.getD []

/-- Classification of a concrete divergent-barrier witness. -/
inductive DivergentKind where
  | mismatchedSite (epoch siteA siteB : Nat)
  | exitWhilePeerParked (countA countB : Nat)
  deriving Repr, DecidableEq, Inhabited

/-- Concrete two-peer barrier-site trace witness from an executed launch. -/
structure BarTraceWitness where
  scope   : UniformScope := .threadgroup
  threadA : Nat
  threadB : Nat
  sitesA  : List Nat
  sitesB  : List Nat
  deriving Repr, DecidableEq, Inhabited

/-- Find the first epoch index where `xs` and `ys` diverge on barrier site ID. -/
def findSiteMismatch (idx : Nat) : List Nat → List Nat → Option (Nat × Nat × Nat)
  | a :: xs, b :: ys => if a != b then some (idx, a, b) else findSiteMismatch (idx + 1) xs ys
  | _, _ => none

/-- Executable divergent-barrier witness checker (`DEFINITE` only on distinct peers with diverging barrier traces). -/
def checkDivergentBarrierWitnessB (w : BarTraceWitness) : Option DivergentKind :=
  if w.threadA == w.threadB then none
  else if w.sitesA.length != w.sitesB.length then
    some (.exitWhilePeerParked w.sitesA.length w.sitesB.length)
  else (findSiteMismatch 0 w.sitesA w.sitesB).map fun (ep, sa, sb) => .mismatchedSite ep sa sb

/-- Classify a barrier uniformity check result (`safe`, `suspect`, or `definite` on verified witness). -/
def classifyBarUniform (staticCertOk : Bool) (wit? : Option BarTraceWitness) : BarTier :=
  if wit?.any (fun w => (checkDivergentBarrierWitnessB w).isSome) then .definite
  else if staticCertOk then .safe else .suspect

def BarTier.toString : BarTier → String
  | .safe => "safe" | .suspect => "suspect" | .definite => "definite"

end AIRLean.Check.BarUniform
