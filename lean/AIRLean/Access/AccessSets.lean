/-!
# Access tables: executable race conditions (`AIRLean.AccessSets`)
-/

namespace AIRLean.AccessSets

inductive Kind where | r | w | a | l deriving DecidableEq, Repr

def Kind.mods : Kind → Bool | .w | .a => true | _ => false
def Kind.atomic : Kind → Bool | .a | .l => true | _ => false

structure Acc where
  th : Nat
  kind : Kind
  val : Nat
  deriving DecidableEq, Repr

def Excl (l : List Acc) : Prop := ∀ x ∈ l, x.kind.mods → ∀ y ∈ l, y.th = x.th
def AtomicOK (l : List Acc) : Prop := ∀ x ∈ l, x.kind.atomic
def lastVal (l : List Acc) (th : Nat) : Option Nat := ((l.filter (·.th == th)).getLast?).map (·.val)

def LastSame (l : List Acc) : Prop :=
  (∀ x ∈ l, x.kind = .w) ∧ ∀ x ∈ l, ∀ y ∈ l, lastVal l x.th = lastVal l y.th

def Safe (l : List Acc) : Prop := Excl l ∨ AtomicOK l ∨ LastSame l

def exclB (l : List Acc) : Bool := l.all fun x => !x.kind.mods || l.all fun y => y.th == x.th
def atomicB (l : List Acc) : Bool := l.all fun x => x.kind.atomic

def lastSameB (l : List Acc) : Bool :=
  l.all (·.kind == .w) && match l with
    | [] => true
    | x0 :: _ => l.all fun x => lastVal l x.th == lastVal l x0.th

def safeB (l : List Acc) : Bool := exclB l || atomicB l || lastSameB l

theorem exclB_iff (l : List Acc) : exclB l = true ↔ Excl l := by
  simp only [exclB, Excl, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq]
  exact ⟨fun h x hx hk y hy => (h x hx).elim (by simp [hk]) (· y hy),
         fun h x hx => by cases hk : x.kind.mods; exact .inl rfl; exact .inr (h x hx hk)⟩

theorem atomicB_iff (l : List Acc) : atomicB l = true ↔ AtomicOK l := by
  simp [atomicB, AtomicOK]

theorem lastSameB_iff (l : List Acc) : lastSameB l = true ↔ LastSame l := by
  unfold lastSameB LastSame
  cases l with
  | nil => simp
  | cons x0 _ =>
    simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq]
    exact ⟨fun ⟨hw, h⟩ => ⟨hw, fun x hx y hy => (h x hx).trans (h y hy).symm⟩,
           fun ⟨hw, h⟩ => ⟨hw, fun x hx => h x hx x0 (.head _)⟩⟩

theorem safeB_iff (l : List Acc) : safeB l = true ↔ Safe l := by
  simp only [safeB, Safe, Bool.or_eq_true, exclB_iff, atomicB_iff, lastSameB_iff, or_assoc]

def Indep (l : List Acc) : Prop := Excl l
def indepB (l : List Acc) : Bool := exclB l
theorem indepB_iff (l : List Acc) : indepB l = true ↔ Indep l := exclB_iff l

def CrossOK (l : List Acc) : Prop := Indep l ∨ AtomicOK l
def crossB (l : List Acc) : Bool := indepB l || atomicB l

theorem crossB_iff (l : List Acc) : crossB l = true ↔ CrossOK l := by
  simp only [crossB, CrossOK, Bool.or_eq_true, indepB_iff, atomicB_iff]

end AIRLean.AccessSets
