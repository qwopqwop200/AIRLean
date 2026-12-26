import AIRLean.Model.BarriersDefs

/-! # Occupancy-bound execution definitions (`Model/ProgressDefs`) -/

namespace AIRLean.Progress
open AIRLean.Barriers (ReflTransGen)
open Classical

set_option linter.unusedSectionVars false

inductive Act (F : Type) where | sig (f : F) | wait (f : F)

structure St where
  launched : Nat
  pc : Nat → Nat → Nat

noncomputable def cnt (p : Nat → Prop) : Nat → Nat
  | 0 => 0 | N + 1 => cnt p N + if p N then 1 else 0

def sumTo (f : Nat → Nat) : Nat → Nat
  | 0 => 0 | N + 1 => sumTo f N + f N

section Model
variable {F : Type} (n m : Nat) (prog : Nat → Nat → List (Act F))

def cur (s : St) (i t : Nat) : Option (Act F) := (prog i t)[s.pc i t]?
def Finished (s : St) (i : Nat) : Prop := ∀ t < m, (prog i t).length ≤ s.pc i t
def IsSet (s : St) (f : F) : Prop := ∃ i t k : Nat, t < m ∧ k < s.pc i t ∧ (prog i t)[k]? = some (.sig f)
noncomputable def resident (s : St) : Nat := cnt (fun i => ¬ Finished m prog s i) s.launched
def adv (s : St) (i t : Nat) : St := { s with pc := fun i' t' => if i' = i ∧ t' = t then s.pc i t + 1 else s.pc i' t' }

inductive Step (C : Nat) : St → St → Prop
  | launch {s : St} : s.launched < n → resident m prog s < C → Step C s { s with launched := s.launched + 1 }
  | sig {s : St} {i t : Nat} {f : F} : i < s.launched → i < n → t < m → cur prog s i t = some (.sig f) → Step C s (adv s i t)
  | wait {s : St} {i t : Nat} {f : F} : i < s.launched → i < n → t < m → cur prog s i t = some (.wait f) → IsSet m prog s f → Step C s (adv s i t)

def start : St := ⟨0, fun _ _ => 0⟩
def Done (s : St) : Prop := s.launched = n ∧ ∀ i < n, Finished m prog s i
def Stuck (C : Nat) (s : St) : Prop := ∀ s', ¬ Step n m prog C s s'
abbrev Reach (C : Nat) (s : St) : Prop := ReflTransGen (Step n m prog C) start s
def remaining (s : St) : Nat := (n - s.launched) + sumTo (fun i => sumTo (fun t => (prog i t).length - s.pc i t) m) n
def Inv (s : St) : Prop := s.launched ≤ n ∧ ∀ i, s.launched ≤ i → ∀ t, s.pc i t = 0

structure Released (τ : Nat → Nat → Nat → Nat) : Prop where
  mono : ∀ i t k, k + 1 < (prog i t).length → τ i t k < τ i t (k + 1)
  rel : ∀ i t k f, i < n → t < m → (prog i t)[k]? = some (.wait f) →
    ∃ j t' q : Nat, t' < m ∧ (prog j t')[q]? = some (.sig f) ∧ (j < i ∨ (j = i ∧ τ j t' q < τ i t k))

end Model

def exProg : Nat → Nat → List (Act Nat) | 0, 0 => [.wait 0] | 2, 0 => [.sig 0] | _, _ => []

end AIRLean.Progress
