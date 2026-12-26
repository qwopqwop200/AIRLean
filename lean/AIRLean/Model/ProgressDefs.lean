import AIRLean.Model.BarriersDefs

/-!
# Occupancy-bound execution definitions (`Model/ProgressDefs`)

Core definitions (`Act`, `St`, `cnt`, `sumTo`, `cur`, `Finished`, `IsSet`, `resident`, `adv`,
`Step`, `start`, `Done`, `Stuck`, `Reach`, `remaining`, `Inv`, `Released`, `exProg`) decoupled from
the termination and hang theorems in `AIRLean.Model.Progress`.
-/

namespace AIRLean.Progress

open AIRLean.Barriers (ReflTransGen)
open Classical

set_option linter.unusedSectionVars false

/-- A cross-threadgroup action of one thread. -/
inductive Act (F : Type) where
  | sig (f : F)
  | wait (f : F)

/-- Threadgroups `0 .. launched-1` have been launched; `pc i t` is the next action of thread
`t` of threadgroup `i`. -/
structure St where
  launched : Nat
  pc : Nat → Nat → Nat

/-- Number of `i < N` with `p i`. -/
noncomputable def cnt (p : Nat → Prop) : Nat → Nat
  | 0 => 0
  | N + 1 => cnt p N + if p N then 1 else 0

/-- Sum of `f k` for `k < N`. -/
def sumTo (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | N + 1 => sumTo f N + f N

section Model
variable {F : Type} (n m : Nat) (prog : Nat → Nat → List (Act F))

/-- The next action of thread `t` of threadgroup `i` (`none`: returned). -/
def cur (s : St) (i t : Nat) : Option (Act F) := (prog i t)[s.pc i t]?

def Finished (s : St) (i : Nat) : Prop := ∀ t < m, (prog i t).length ≤ s.pc i t

/-- Flag `f` has been set: some thread has executed a `sig f`. -/
def IsSet (s : St) (f : F) : Prop :=
  ∃ i t k : Nat, t < m ∧ k < s.pc i t ∧ (prog i t)[k]? = some (.sig f)

/-- Launched threadgroups that have not finished. -/
noncomputable def resident (s : St) : Nat := cnt (fun i => ¬ Finished m prog s i) s.launched

def adv (s : St) (i t : Nat) : St :=
  { s with pc := fun i' t' => if i' = i ∧ t' = t then s.pc i t + 1 else s.pc i' t' }

/-- The occupancy-bound scheduler with capacity `C`. -/
inductive Step (C : Nat) : St → St → Prop
  | launch {s : St} : s.launched < n → resident m prog s < C →
      Step C s { s with launched := s.launched + 1 }
  | sig {s : St} {i t : Nat} {f : F} : i < s.launched → i < n → t < m →
      cur prog s i t = some (.sig f) → Step C s (adv s i t)
  | wait {s : St} {i t : Nat} {f : F} : i < s.launched → i < n → t < m →
      cur prog s i t = some (.wait f) → IsSet m prog s f → Step C s (adv s i t)

def start : St := ⟨0, fun _ _ => 0⟩

def Done (s : St) : Prop := s.launched = n ∧ ∀ i < n, Finished m prog s i

def Stuck (C : Nat) (s : St) : Prop := ∀ s', ¬ Step n m prog C s s'

abbrev Reach (C : Nat) (s : St) : Prop := ReflTransGen (Step n m prog C) start s

/-- Unlaunched threadgroups plus the actions every thread has left. -/
def remaining (s : St) : Nat :=
  (n - s.launched) + sumTo (fun i => sumTo (fun t => (prog i t).length - s.pc i t) m) n

/-- At most `n` launched; unlaunched threadgroups have not moved. -/
def Inv (s : St) : Prop := s.launched ≤ n ∧ ∀ i, s.launched ≤ i → ∀ t, s.pc i t = 0

/-- Every `wait` is released by a `sig` of an earlier threadgroup, or by a `sig` of its own
threadgroup that comes earlier in time `τ`, where `τ` orders each thread's actions (program
order). The interpreter's sequential run (threadgroups one after another in index order, none
parked) provides `τ`: its step counter. -/
structure Released (τ : Nat → Nat → Nat → Nat) : Prop where
  mono : ∀ i t k, k + 1 < (prog i t).length → τ i t k < τ i t (k + 1)
  rel : ∀ i t k f, i < n → t < m → (prog i t)[k]? = some (.wait f) →
    ∃ j t' q : Nat, t' < m ∧ (prog j t')[q]? = some (.sig f) ∧
      (j < i ∨ (j = i ∧ τ j t' q < τ i t k))

end Model

/-- Threadgroup 0 waits for flag 0, threadgroup 1 does nothing, threadgroup 2 sets flag 0. -/
def exProg : Nat → Nat → List (Act Nat)
  | 0, 0 => [.wait 0]
  | 2, 0 => [.sig 0]
  | _, _ => []

end AIRLean.Progress
