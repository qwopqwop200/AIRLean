import AIRLean.IR.Syntax

/-!
# Runtime values

Shared `UInt64`/byte-oriented value, pointer, fault, and shuffle-mask types for the evaluator.
-/

namespace AIRLean.Sem
open AIRLean.IR

structure Ptr where
  alloc : Nat
  off : Int
  deriving Repr, BEq, DecidableEq, Inhabited, Hashable

def Ptr.null : Ptr := ⟨0, 0⟩

inductive Val where
  | int (w : Nat) (bits : UInt64)
  | wide (w : Nat) (lo hi : UInt64)
  | flt (k : FKind) (bits : UInt64)
  | ptr (as : AddrSpace) (p : Ptr)
  | poison (ty : Ty)
  | undef (ty : Ty)
  | vec (elems : Array Val)
  | agg (elems : Array Val)
  deriving Repr, Inhabited

@[inline] def mask (w : Nat) : UInt64 :=
  if w ≥ 64 then 0xFFFFFFFFFFFFFFFF else ((1 : UInt64) <<< w.toUInt64) - 1

@[inline] def okWide (w : Nat) : Bool := 64 < w && w ≤ 128

def wideOfNat (w : Nat) (x : Nat) : Val :=
  let m := x % 2 ^ w
  .wide w (UInt64.ofNat (m % 2 ^ 64)) (UInt64.ofNat (m / 2 ^ 64))

def wideOfInt (w : Nat) (x : Int) : Val := wideOfNat w (x % (2 ^ w : Int)).toNat

def wideToNat (w : Nat) (lo hi : UInt64) : Nat :=
  (lo.toNat + (hi &&& mask (w - 64)).toNat * 2 ^ 64) % 2 ^ w

def wideToInt (w : Nat) (lo hi : UInt64) : Int :=
  let u := wideToNat w lo hi
  if u ≥ 2 ^ (w - 1) then (u : Int) - (2 ^ w : Int) else (u : Int)

inductive Fault where
  | oob (alloc : Nat) (off : Int) (bytes : Nat) (size : Nat) (write : Bool)
  | nullDeref (write : Bool)
  | dead (alloc : Nat) (write : Bool)
  | constWrite (alloc : Nat) (off : Int) (bytes : Nat)
  | divByZero
  | divOverflow
  | unreachable
  | uninit (alloc : Nat) (off : Int) (bytes : Nat)
  | poisonUse (what : String)
  | unsupported (what : String)
  | budget
  deriving Repr, Inhabited

abbrev R := Except Fault

structure Shuf where
  mask : Array (Option Nat)
  n1 : Nat := 0
  n2 : Nat := 0
  keep : Nat := 0
  sets : Array (Nat × Option Nat) := #[]
  inRange : Bool := false
  deriving Repr, Inhabited

def Shuf.keepOf (mask : Array (Option Nat)) (n1 n2 : Nat) : Nat :=
  let sz := mask.size; let last := mask[sz - 1]?.getD none
  if sz > 0 && sz == n2 && last == some (n1 + sz - 1) then 1
  else if sz > 0 && sz == n1 && last == some (sz - 1) then 2 else 0

def Shuf.make (mask : Array (Option Nat)) (n1 n2 : Nat) : Shuf :=
  let keep := Shuf.keepOf mask n1 n2
  let sets := (mask.zipIdx).filterMap fun (m, i) => match m with
    | some k => if (keep == 1 && k == n1 + i) || (keep == 2 && k == i) then none else some (i, m)
    | none => if keep == 0 then none else some (i, m)
  { mask, n1, n2, keep, sets, inRange := mask.all fun | some k => k < n1 + n2 | none => true }

end AIRLean.Sem
