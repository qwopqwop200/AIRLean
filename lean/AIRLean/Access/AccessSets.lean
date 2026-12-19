/-!
# Access tables: an executable form of the race conditions

The theorems take their hypotheses on footprints: `Atomics.Safe` (every address of a barrier
interval is `Excl`, `AtomicOK` or `LastSame`) inside a threadgroup, `Grid.Indep` across
threadgroups. This file states the same conditions on an *access table*, the list of accesses
the interpreter recorded at one address, and gives Boolean checks proved equal to them
(`safeB_iff`, `indepB_iff`). `lean/Cmd/AccessCheck.lean` runs the checks on tables exported from the
interpreter by `tests/leancheck.py` for `tests/lean/test_lean.py`, independently of the
interpreter's own race check.

What a table holds: for one address, every access in recording order (each thread's accesses in
its program order), with the thread (or threadgroup), the kind (plain read, plain write, atomic)
and the value a plain write stored. What it cannot hold: the update functions of atomics and
whether their returned values are used, so `AtomicOK` here is only the footprint part of
`Atomics.AtomicOK` (every access is atomic); the commutation and unused-result conditions stay
unchecked, as in the interpreter. An atomic that did not write (a load, a failed
compare-exchange) is kind `l`: a read for `Excl` (in `Atomics` an atomic load is a read, `rd`)
and atomic for `AtomicOK`, which accepts it beyond `Atomics.AtomicOK` (that asks for no reads),
as the interpreter does (it compares no pair of atomics).

`CrossOK` is the across-threadgroup condition the interpreter checks: `Grid.Indep` (`Excl` with
threadgroups for threads), or atomics only. Cross-threadgroup atomics are outside `Model/Grid.lean`.
-/

namespace AIRLean.AccessSets

inductive Kind where
  | r | w | a | l
  deriving DecidableEq, Repr

/-- The access modifies the address: a plain write or an atomic that wrote. -/
def Kind.mods : Kind → Bool
  | .w | .a => true
  | _ => false

def Kind.atomic : Kind → Bool
  | .a | .l => true
  | _ => false

/-- One recorded access to an address: thread (or threadgroup), kind, value written. -/
structure Acc where
  th : Nat
  kind : Kind
  val : Nat
  deriving DecidableEq, Repr

/-- `Atomics.Excl`: an address modified by one thread is not touched by another. -/
def Excl (l : List Acc) : Prop := ∀ x ∈ l, x.kind.mods → ∀ y ∈ l, y.th = x.th

/-- The footprint part of `Atomics.AtomicOK`: every access is atomic. -/
def AtomicOK (l : List Acc) : Prop := ∀ x ∈ l, x.kind.atomic

/-- The value of thread `th`'s last access in the table. -/
def lastVal (l : List Acc) (th : Nat) : Option Nat :=
  ((l.filter (fun x => x.th == th)).getLast?).map (·.val)

/-- `Atomics.LastSame`: only plain writes, and every writer's last value is the same. -/
def LastSame (l : List Acc) : Prop :=
  (∀ x ∈ l, x.kind = .w) ∧ ∀ x ∈ l, ∀ y ∈ l, lastVal l x.th = lastVal l y.th

/-- `Atomics.Safe`, at one address. -/
def Safe (l : List Acc) : Prop := Excl l ∨ AtomicOK l ∨ LastSame l

def exclB (l : List Acc) : Bool := l.all fun x => !x.kind.mods || l.all fun y => y.th == x.th

def atomicB (l : List Acc) : Bool := l.all fun x => x.kind.atomic

/-- All writes, and every thread's last value equals the first thread's (quadratic, not cubic). -/
def lastSameB (l : List Acc) : Bool :=
  l.all (fun x => x.kind == .w) &&
    match l with
    | [] => true
    | x0 :: _ => l.all fun x => lastVal l x.th == lastVal l x0.th

def safeB (l : List Acc) : Bool := exclB l || atomicB l || lastSameB l

theorem exclB_iff (l : List Acc) : exclB l = true ↔ Excl l := by
  simp only [exclB, Excl, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq]
  constructor
  · intro h x hx hk y hy
    rcases h x hx with h | h
    · simp [h] at hk
    · exact h y hy
  · intro h x hx
    cases hk : x.kind.mods
    · exact Or.inl rfl
    · exact Or.inr (h x hx hk)

theorem atomicB_iff (l : List Acc) : atomicB l = true ↔ AtomicOK l := by
  simp [atomicB, AtomicOK]

theorem lastSameB_iff (l : List Acc) : lastSameB l = true ↔ LastSame l := by
  unfold lastSameB LastSame
  cases l with
  | nil => simp
  | cons x0 t =>
    simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq]
    constructor
    · rintro ⟨hw, h⟩
      exact ⟨hw, fun x hx y hy => (h x hx).trans (h y hy).symm⟩
    · rintro ⟨hw, h⟩
      exact ⟨hw, fun x hx => h x hx x0 List.mem_cons_self⟩

/-- **The executable check is the definition.** -/
theorem safeB_iff (l : List Acc) : safeB l = true ↔ Safe l := by
  simp only [safeB, Safe, Bool.or_eq_true, exclB_iff, atomicB_iff, lastSameB_iff, or_assoc]

/-- `Grid.Indep` at one device address: with `th` the threadgroup, an address modified by one
threadgroup is not touched by another (every interval of every threadgroup pooled). -/
def Indep (l : List Acc) : Prop := Excl l

def indepB (l : List Acc) : Bool := exclB l

theorem indepB_iff (l : List Acc) : indepB l = true ↔ Indep l := exclB_iff l

/-- Across threadgroups (`th` the threadgroup): `Indep`, or only atomics. -/
def CrossOK (l : List Acc) : Prop := Indep l ∨ AtomicOK l

def crossB (l : List Acc) : Bool := indepB l || atomicB l

theorem crossB_iff (l : List Acc) : crossB l = true ↔ CrossOK l := by
  simp only [crossB, CrossOK, Bool.or_eq_true, indepB_iff, atomicB_iff]

end AIRLean.AccessSets
