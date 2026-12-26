import AIRLean.Prove.LoopSummaryDefs
import AIRLean.Prove.SweepDisjointDefs

/-!
# Runtime Definitions for `AIRLean.Prove.RelSim`

Lightweight runtime definitions (`writeMem`, `MapFrame`, `rebaseMem`, `runUnits`, `IterBijection`,
`runFin`, `reduceFin`, `AffineLoopState`, `TiledAffineState`, `PingPongMachineState`,
`ppMachineAcc`) decoupled from the relational simulation and refinement proofs in
`AIRLean.Prove.RelSim`.
-/

namespace AIRLean.Prove.RelSim

open AIRLean.Prove.LoopSummary
open AIRLean.Prove.SweepDisjoint

/-! ## Disjoint-Write Memory Rebasing (`MapFrame`, `rebaseMem`) -/

section MapFrameSec

/-- Pointwise memory update at address `a`. -/
def writeMem {A B : Type} [DecidableEq A] (m : A → B) (a : A) (v : B) : A → B :=
  fun x => if x = a then v else m x

/-- A pending store frame: an ordered log of `(address, value)` writes accumulated by a segment
or loop iteration before rebasing onto a base memory. -/
structure MapFrame (A B : Type) where
  writes : List (A × B)
  deriving Repr, BEq, Inhabited

namespace MapFrame

def empty {A B : Type} : MapFrame A B := ⟨[]⟩

def append {A B : Type} (f1 f2 : MapFrame A B) : MapFrame A B :=
  ⟨f1.writes ++ f2.writes⟩

end MapFrame

/-- Apply (rebase) a pending store frame onto a base memory `base`. -/
def rebaseMem {A B : Type} [DecidableEq A] (frame : MapFrame A B) (base : A → B) : A → B :=
  frame.writes.foldl (fun m kv => writeMem m kv.1 kv.2) base

end MapFrameSec

/-! ## Finite Iteration-Order Permutation (`IterBijection`, `runUnits`, `runFin`, `reduceFin`) -/

section ReorderSec

/-- Run a list of unit effects `ks` sequentially on memory `m`. -/
def runUnits {A B κ : Type} (eff : κ → (A → B) → (A → B)) (m : A → B) (ks : List κ) : A → B :=
  ks.foldl (fun acc k => eff k acc) m

/-- A finite iteration-order bijection (`rank` / `count` permutation) on `Fin count`, mapping
source iteration `i` to target execution order `rank i` with explicit inverse `inv`. -/
structure IterBijection (count : Nat) where
  rank : Fin count → Fin count
  inv : Fin count → Fin count
  left_inv : ∀ i, inv (rank i) = i
  right_inv : ∀ j, rank (inv j) = j

namespace IterBijection

def id (count : Nat) : IterBijection count where
  rank := fun i => i
  inv := fun i => i
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

def symm {count : Nat} (π : IterBijection count) : IterBijection count where
  rank := π.inv
  inv := π.rank
  left_inv := π.right_inv
  right_inv := π.left_inv

def comp {count : Nat} (π2 π1 : IterBijection count) : IterBijection count where
  rank := fun i => π2.rank (π1.rank i)
  inv := fun j => π1.inv (π2.inv j)
  left_inv := fun i => by simp [π2.left_inv, π1.left_inv]
  right_inv := fun j => by simp [π1.right_inv, π2.right_inv]

end IterBijection

/-- Execute `n` indexed effects `0, 1, ..., n - 1` on initial state `m`. -/
def runFin {M : Type} {n : Nat} (eff : Fin n → M → M) (m : M) : M :=
  (List.finRange n).foldl (fun acc i => eff i acc) m

/-- Additive reduction of `n` terms `term 0, ..., term (n - 1)` in a semiring `ops`. -/
def reduceFin {α : Type} {n : Nat} (ops : SemiringOps α) (term : Fin n → α) (init : α) : α :=
  (List.finRange n).foldl (fun acc i => ops.add acc (term i)) init

end ReorderSec

/-! ## Loop-Summary Machine States -/

section LoopSummaryBridge

/-- Execution state of a step-by-step affine recurrence loop (`pending` steps, `acc` value). -/
structure AffineLoopState (α : Type) where
  pending : List (α × α)
  acc : α
  deriving Repr, BEq

/-- Execution state of a chunked/tiled affine loop: either a flat step list (baseline) or a list
of tile chunks (candidate), sharing a uniform tagged state type for `RelSim` / `RegionRefines`. -/
inductive TiledAffineState (α : Type) where
  | flat (steps : List (α × α)) (acc : α)
  | tiled (chunks : List (List (α × α))) (acc : α)
  deriving Repr, BEq

/-- Extract the accumulator value from a `TiledAffineState`. -/
def TiledAffineState.getAcc {α : Type} : TiledAffineState α → α
  | .flat _ x => x
  | .tiled _ x => x

/-- Tagged machine state comparing a single-buffer sequential tile loop (`seq`) against a
2-slot double-buffered ping-pong pipeline (`pp` / `ppUnrolled2`). Notice the internal states
differ completely (`PingPongState` carries `slot0`, `slot1`, `epoch`, `readSlot`, `writeSlot`). -/
inductive PingPongMachineState (T Acc : Type) where
  | seq (done : Bool) (n : Nat) (acc : Acc)
  | pp (done : Bool) (n : Nat) (st : PingPongState T Acc)
  deriving Repr, BEq

def ppMachineAcc {T Acc : Type} : PingPongMachineState T Acc → Acc
  | .seq _ _ a => a
  | .pp _ _ st => st.acc

end LoopSummaryBridge

end AIRLean.Prove.RelSim
