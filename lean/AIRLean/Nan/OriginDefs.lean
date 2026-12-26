import AIRLean.Sem.Float
import AIRLean.Nan.Count

/-!
# Runtime NaN/Inf origin scanner (`Nan/OriginDefs`)

Executable definitions for `AIRLean.Nan.origin`, decoupled from `AIRLean.Sem.FloatProof`.
-/

namespace AIRLean.Nan
open AIRLean.IR (FKind)

inductive Elem where
  | float (k : FKind) | packed (pk : PFKind) | int | param | unknown
  deriving DecidableEq, Repr

inductive Acc where
  | read | write | readWrite
  deriving DecidableEq, Repr

structure Out where
  nan : Nat
  inf : Nat
  new : Option UInt64
  old : Option UInt64
  via : String
  deriving Repr

structure Bind where
  index : Nat
  elem : Elem
  acc : Acc
  exact : Bool
  inNan : Nat
  inInf : Nat
  out : Option Out
  deriving Repr

structure Launch where
  seq : Nat
  skip : Option String
  binds : List Bind
  deriving Repr

def Elem.name : Elem → String
  | .float .half => "half" | .float .bfloat => "bfloat" | .float .double => "double"
  | .float .float => "float" | .packed pk => pk.name
  | .int => "int" | .param => "param" | .unknown => "unknown"

structure Judge where
  outputs : List (Nat × String × Nat × Nat × String)
  bad : List String
  nanIn : List Nat
  deriving Repr, DecidableEq

def Bind.reads (b : Bind) : Bool := b.elem != .param && b.acc != .write

def badOf (b : Bind) : List String :=
  if !b.reads then []
  else if b.elem == .unknown then [s!"binding {b.index} has no known element type"]
  else if !b.exact then [s!"binding {b.index} is not exact"] else []

def nanInOf (b : Bind) : List Nat :=
  match b.elem with
  | .float _ | .packed _ => if b.reads && b.exact && b.inNan + b.inInf > 0 then [b.index] else []
  | _ => []

open AIRLean.Sem.Float in
def witnessOk (k : FKind) (o : Out) : Bool :=
  match o.new with
  | some w => w.toNat < 2 ^ k.bits && (isNaN k w || isInf k w) && o.old != some w
  | none => false

def witnessOkPacked (pk : PFKind) (o : Out) : Bool :=
  match o.new with
  | some w => w.toNat < 256 && (pk.isNaN w || pk.isInf w) && o.old != some w
  | none => false

def outsOf (b : Bind) : Except String (List (Nat × String × Nat × Nat × String)) :=
  let ok? := match b.elem, b.out with
    | .float k, some o => some (o, witnessOk k o)
    | .packed pk, some o => some (o, witnessOkPacked pk o)
    | _, _ => none
  match ok? with
  | some (o, ok) =>
    if b.acc == .read || o.nan + o.inf == 0 then pure []
    else if ok then pure [(b.index, b.elem.name, o.nan, o.inf, o.via)]
    else throw s!"binding {b.index}: the first changed NaN/Inf element is not NaN or Inf"
  | none => pure []

def judge : List Bind → Except String Judge
  | [] => pure ⟨[], [], []⟩
  | b :: bs => do
    let o ← outsOf b
    let j ← judge bs
    pure ⟨o ++ j.outputs, badOf b ++ j.bad, nanInOf b ++ j.nanIn⟩

structure St where
  judged : Nat
  firstOut : Option (Nat × Judge)
  firstIn : Option (Nat × Judge)

def scan (st : St) : List Launch → Except String (St × Option (Nat × Judge))
  | [] => pure (st, none)
  | l :: ls =>
    match l.skip with
    | some _ => scan st ls
    | none => do
      let j ← judge l.binds
      let st := { st with judged := st.judged + 1,
                          firstIn := st.firstIn <|> if j.nanIn.isEmpty then none else some (l.seq, j) }
      if j.outputs.isEmpty then scan st ls
      else if !(j.bad.isEmpty && j.nanIn.isEmpty) then
        scan { st with firstOut := st.firstOut <|> some (l.seq, j) } ls
      else pure (st, some (l.seq, j))

def origin (ls : List Launch) : Except String (St × Option (Nat × Judge)) := do
  let (st, o) ← scan ⟨0, none, none⟩ ls
  let fi := match st.firstIn, o with
    | some (s, _), some (s', _) => if s ≥ s' then none else st.firstIn
    | x, _ => x
  return ({ st with firstIn := fi }, o)

end AIRLean.Nan
