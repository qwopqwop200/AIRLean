import AIRLean.Model.Epoch

/-!
# Barrier scheduler definitions (`Model/BarriersDefs`)

Executable and specification definitions for the finite threadgroup barrier scheduler (`Instr`,
`ReflTransGen`, `Enum`, `sites`, `nb`, `cur`, `SStep`, `AStep`, `Done`, `Stuck`, `Sync`, `start`,
`remaining`), decoupled from the progress/deadlock theorems in `AIRLean.Model.Barriers`.
-/

namespace AIRLean.Barriers

open AIRLean.Epoch (upd)

set_option linter.unusedSectionVars false

universe u

/-- An instruction: non-blocking step, or threadgroup barrier at call site `t`. -/
inductive Instr (T : Type u) where
  | op
  | bar (t : T)

variable {ι T : Type u}

/-- Reflexive-transitive closure. -/
inductive ReflTransGen {β : Type u} (r : β → β → Prop) (a : β) : β → Prop
  | refl : ReflTransGen r a a
  | tail {b c : β} : ReflTransGen r a b → r b c → ReflTransGen r a c

/-- A finite type: a list holding every element. -/
class Enum (ι : Type u) where
  elems : List ι
  complete : ∀ i, i ∈ elems

def Instr.site : Instr T → Option T
  | .op => none
  | .bar t => some t

/-- The barrier call sites of an instruction list, in order. -/
def sites (l : List (Instr T)) : List T := l.filterMap Instr.site

/-- Number of barriers among the first `k` instructions. -/
def nb (l : List (Instr T)) (k : Nat) : Nat := (sites (l.take k)).length

section Sched
variable [Enum ι] [DecidableEq ι] (prog : ι → List (Instr T))

/-- The instruction thread `i` is at (`none`: returned). -/
def cur (pc : ι → Nat) (i : ι) : Option (Instr T) := (prog i)[pc i]?

/-- Metal-specification scheduler. -/
inductive SStep : (ι → Nat) → (ι → Nat) → Prop
  | op {pc : ι → Nat} {i : ι} : cur prog pc i = some .op → SStep pc (upd pc i (pc i + 1))
  | bar {pc : ι → Nat} : (∀ i, ∃ t, cur prog pc i = some (.bar t)) → SStep pc (fun i => pc i + 1)

/-- Apple-GPU / interpreter scheduler: returned threads do not block barriers. -/
inductive AStep : (ι → Nat) → (ι → Nat) → Prop
  | op {pc : ι → Nat} {i : ι} : cur prog pc i = some .op → AStep pc (upd pc i (pc i + 1))
  | bar {pc : ι → Nat} : (∃ i t, cur prog pc i = some (.bar t)) →
      (∀ i, cur prog pc i = none ∨ ∃ t, cur prog pc i = some (.bar t)) →
      AStep pc (fun i => if cur prog pc i = none then pc i else pc i + 1)

/-- All threads have returned. -/
def Done (pc : ι → Nat) : Prop := ∀ i, cur prog pc i = none

/-- No step is possible. -/
def Stuck (R : (ι → Nat) → (ι → Nat) → Prop) (pc : ι → Nat) : Prop := ∀ pc', ¬ R pc pc'

/-- Every thread has passed the same number of barriers. -/
def Sync (pc : ι → Nat) : Prop := ∀ i j, nb (prog i) (pc i) = nb (prog j) (pc j)

def start : ι → Nat := fun _ => 0

/-- Remaining work: decreases with every step of either scheduler. -/
def remaining (pc : ι → Nat) : Nat := (Enum.elems.map fun i => (prog i).length - pc i).sum

end Sched

end AIRLean.Barriers
