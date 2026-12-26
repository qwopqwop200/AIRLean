import Lean.Data.Json

/-!
# Runtime Barrier Uniformity & Divergent-Barrier Witness Definitions (`Check/BarUniformDefs.lean`)

Executable types, static uniformity certificate checker (`checkBarUniformCertB`), concrete
divergent-barrier witness checker (`checkDivergentBarrierWitnessB`), tier classifier
(`classifyBarUniform`), and JSON serializers decoupled from the barrier-scheduler proofs in
`AIRLean.Check.BarUniform`.
-/

namespace AIRLean.Check.BarUniform

open Lean (Json)

/-- Synchronization scope for barrier uniformity tracking. -/
inductive UniformScope where
  | simdgroup
  | threadgroup
  deriving Repr, DecidableEq, Inhabited

/-- Finding tier: static uniformity failure is strictly `suspect`; only a verified concrete
witness trace produces `definite`. -/
inductive BarTier where
  | safe
  | suspect
  | definite
  deriving Repr, DecidableEq, Inhabited

/-- Block metadata for loop-carried barrier uniformity verification.
* `condUniform = true`: the block's branch / loop-exit condition is uniform across `scope` (all
  threads in `scope` take the same successor, including loop back-edges).
* `condUniform = false`: thread-dependent branch; `joinBlock?` gives the reconvergence target
  where uniformity is restored provided the divergent region executes zero barriers.
* `barriers`: ordered list of barrier call-site IDs executed unconditionally in this block. -/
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

/-- Executable verifier for an inductive loop-carried uniformity certificate `blockUniform`:
1. `blockUniform.size == cfg.blocks.size`, `cfg.entry < n`, and `blockUniform[cfg.entry]! = true`.
2. Every block `u < n` containing a barrier has `blockUniform[u]! = true` (no barrier in a
   non-uniform block).
3. Every block `u < n` with `blockUniform[u]! = true` satisfies:
   * if `u.condUniform = true`: every successor `v ∈ u.succs` has `v < n` and `blockUniform[v]! = true`;
   * if `u.condUniform = false`: `u.joinBlock? = some j` with `j < n` and `blockUniform[j]! = true`,
     and every successor `v ∈ u.succs` has `v < n` and (`v = j ∨ blockUniform[v]! = false`).
4. Every non-uniform block `x < n` (`blockUniform[x]! = false`) has `x.barriers = []` and every
   successor `v ∈ x.succs` has `v < n`. -/
def checkBarUniformCertB (cfg : BarUniformCfg) (blockUniform : Array Bool) : Bool :=
  let n := cfg.blocks.size
  (blockUniform.size == n) &&
  decide (cfg.entry < n) &&
  blockUniform.getD cfg.entry false &&
  (List.range n).all fun u =>
    let blk := cfg.blocks[u]!
    if blockUniform[u]! then
      if blk.condUniform then
        blk.succs.all fun v => decide (v < n) && blockUniform.getD v false
      else
        match blk.joinBlock? with
        | none => false
        | some j =>
          decide (j < n) && blockUniform.getD j false &&
          blk.succs.all fun v => decide (v < n) && (v == j || !blockUniform.getD v false)
    else
      blk.barriers.isEmpty &&
      blk.succs.all fun v => decide (v < n)

/-- Concatenate all barrier sites executed along a block path `path`. -/
def barriersOnPath (cfg : BarUniformCfg) (path : List Nat) : List Nat :=
  path.flatMap fun id => (cfg.blocks[id]?).map (·.barriers) |>.getD []

/-! ## Concrete Divergent-Barrier Witness Checker (`DEFINITE` Only on Witness) -/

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
  | [], [] => none
  | a :: xs, b :: ys =>
    if a != b then some (idx, a, b) else findSiteMismatch (idx + 1) xs ys
  | _, _ => none

/-- **Executable Divergent-Barrier Witness Checker**:
returns `some kind` (`DEFINITE`) ONLY when `w.threadA ≠ w.threadB` and either:
* `w.sitesA.length ≠ w.sitesB.length` (`exitWhilePeerParked`), or
* `w.sitesA` and `w.sitesB` arrive at different barrier call sites at some epoch (`mismatchedSite`). -/
def checkDivergentBarrierWitnessB (w : BarTraceWitness) : Option DivergentKind :=
  if w.threadA == w.threadB then none
  else if w.sitesA.length != w.sitesB.length then
    some (.exitWhilePeerParked w.sitesA.length w.sitesB.length)
  else
    match findSiteMismatch 0 w.sitesA w.sitesB with
    | some (ep, sa, sb) => some (.mismatchedSite ep sa sb)
    | none => none

/-- Classify a barrier uniformity check result:
* Static cert passes => `safe`
* Static cert fails with NO concrete witness => `suspect` (NEVER `definite`)
* Concrete witness verified => `definite`. -/
def classifyBarUniform (staticCertOk : Bool) (wit? : Option BarTraceWitness) : BarTier :=
  match wit? with
  | some w =>
    if (checkDivergentBarrierWitnessB w).isSome then .definite
    else if staticCertOk then .safe else .suspect
  | none =>
    if staticCertOk then .safe else .suspect

/-! ## JSON Serialization -/

def BarTier.toString : BarTier → String
  | .safe => "safe"
  | .suspect => "suspect"
  | .definite => "definite"

def BarTraceWitness.toJson (w : BarTraceWitness) : Json :=
  Json.mkObj [
    ("thread_a", Json.num w.threadA),
    ("thread_b", Json.num w.threadB),
    ("sites_a", Json.arr (w.sitesA.toArray.map fun (x : Nat) => Json.num x)),
    ("sites_b", Json.arr (w.sitesB.toArray.map fun (x : Nat) => Json.num x)),
    ("definite_divergent", Json.bool (checkDivergentBarrierWitnessB w).isSome)
  ]

end AIRLean.Check.BarUniform
