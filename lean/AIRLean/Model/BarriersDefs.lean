import AIRLean.Model.Epoch

/-! # Barrier scheduler definitions (`Model/BarriersDefs`) -/

namespace AIRLean.Barriers
open AIRLean.Epoch (upd)

set_option linter.unusedSectionVars false

universe u

inductive Instr (T : Type u) where | op | bar (t : T)

variable {ι T : Type u}

inductive ReflTransGen {β : Type u} (r : β → β → Prop) (a : β) : β → Prop
  | refl : ReflTransGen r a a
  | tail {b c : β} : ReflTransGen r a b → r b c → ReflTransGen r a c

class Enum (ι : Type u) where
  elems : List ι
  complete : ∀ i, i ∈ elems

def Instr.site : Instr T → Option T | .op => none | .bar t => some t
def sites (l : List (Instr T)) : List T := l.filterMap Instr.site
def nb (l : List (Instr T)) (k : Nat) : Nat := (sites (l.take k)).length

section Sched
variable [Enum ι] [DecidableEq ι] (prog : ι → List (Instr T))

def cur (pc : ι → Nat) (i : ι) : Option (Instr T) := (prog i)[pc i]?

inductive SStep : (ι → Nat) → (ι → Nat) → Prop
  | op {pc : ι → Nat} {i : ι} : cur prog pc i = some .op → SStep pc (upd pc i (pc i + 1))
  | bar {pc : ι → Nat} : (∀ i, ∃ t, cur prog pc i = some (.bar t)) → SStep pc (fun i => pc i + 1)

inductive AStep : (ι → Nat) → (ι → Nat) → Prop
  | op {pc : ι → Nat} {i : ι} : cur prog pc i = some .op → AStep pc (upd pc i (pc i + 1))
  | bar {pc : ι → Nat} : (∃ i t, cur prog pc i = some (.bar t)) →
      (∀ i, cur prog pc i = none ∨ ∃ t, cur prog pc i = some (.bar t)) →
      AStep pc (fun i => if cur prog pc i = none then pc i else pc i + 1)

def Done (pc : ι → Nat) : Prop := ∀ i, cur prog pc i = none
def Stuck (R : (ι → Nat) → (ι → Nat) → Prop) (pc : ι → Nat) : Prop := ∀ pc', ¬ R pc pc'
def Sync (pc : ι → Nat) : Prop := ∀ i j, nb (prog i) (pc i) = nb (prog j) (pc j)
def start : ι → Nat := fun _ => 0
def remaining (pc : ι → Nat) : Nat := (Enum.elems.map fun i => (prog i).length - pc i).sum

end Sched

end AIRLean.Barriers
