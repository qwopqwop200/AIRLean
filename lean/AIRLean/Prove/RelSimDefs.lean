import AIRLean.Prove.LoopSummaryDefs
import AIRLean.Prove.SweepDisjointDefs

namespace AIRLean.Prove.RelSim
open AIRLean.Prove.LoopSummary AIRLean.Prove.SweepDisjoint

def writeMem {A B : Type} [DecidableEq A] (m : A → B) (a : A) (v : B) : A → B :=
  fun x => if x = a then v else m x

structure MapFrame (A B : Type) where
  writes : List (A × B)
  deriving Repr, BEq, Inhabited

namespace MapFrame
def empty {A B : Type} : MapFrame A B := ⟨[]⟩
def append {A B : Type} (f1 f2 : MapFrame A B) : MapFrame A B := ⟨f1.writes ++ f2.writes⟩
end MapFrame

def rebaseMem {A B : Type} [DecidableEq A] (frame : MapFrame A B) (base : A → B) : A → B :=
  frame.writes.foldl (fun m kv => writeMem m kv.1 kv.2) base

def runUnits {A B κ : Type} (eff : κ → (A → B) → (A → B)) (m : A → B) (ks : List κ) : A → B :=
  ks.foldl (fun acc k => eff k acc) m

structure IterBijection (count : Nat) where
  rank : Fin count → Fin count
  inv : Fin count → Fin count
  left_inv : ∀ i, inv (rank i) = i
  right_inv : ∀ j, rank (inv j) = j

namespace IterBijection
def id (count : Nat) : IterBijection count := ⟨fun i => i, fun i => i, fun _ => rfl, fun _ => rfl⟩
def symm {count : Nat} (π : IterBijection count) : IterBijection count := ⟨π.inv, π.rank, π.right_inv, π.left_inv⟩
def comp {count : Nat} (π2 π1 : IterBijection count) : IterBijection count :=
  ⟨fun i => π2.rank (π1.rank i), fun j => π1.inv (π2.inv j),
   fun i => by simp [π2.left_inv, π1.left_inv], fun j => by simp [π1.right_inv, π2.right_inv]⟩
end IterBijection

def runFin {M : Type} {n : Nat} (eff : Fin n → M → M) (m : M) : M :=
  (List.finRange n).foldl (fun acc i => eff i acc) m

def reduceFin {α : Type} {n : Nat} (ops : SemiringOps α) (term : Fin n → α) (init : α) : α :=
  (List.finRange n).foldl (fun acc i => ops.add acc (term i)) init

structure AffineLoopState (α : Type) where
  pending : List (α × α)
  acc : α
  deriving Repr, BEq

inductive TiledAffineState (α : Type) where
  | flat (steps : List (α × α)) (acc : α)
  | tiled (chunks : List (List (α × α))) (acc : α)
  deriving Repr, BEq

def TiledAffineState.getAcc {α : Type} : TiledAffineState α → α
  | .flat _ x | .tiled _ x => x

inductive PingPongMachineState (T Acc : Type) where
  | seq (done : Bool) (n : Nat) (acc : Acc)
  | pp (done : Bool) (n : Nat) (st : PingPongState T Acc)
  deriving Repr, BEq

def ppMachineAcc {T Acc : Type} : PingPongMachineState T Acc → Acc
  | .seq _ _ a => a | .pp _ _ st => st.acc

end AIRLean.Prove.RelSim
