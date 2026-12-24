import AIRLean.Sem.Float
import AIRLean.Nan.Count

/-!
# Runtime NaN/Inf origin scanner (`Nan/OriginDefs`)

Executable definitions for `AIRLean.Nan.origin`, decoupled from `AIRLean.Sem.FloatProof`
so `Cmd.NanCheck` does not pull the float proof stack into `airlean-bin`.
-/

namespace AIRLean.Nan
open AIRLean.IR (FKind)

/-- A binding's element type (`nan.binding_kinds`): a float format, integers, host parameters
(a constant-space struct, not checked), or unknown. -/
inductive Elem where
  | float (k : FKind) | packed (pk : PFKind) | int | param | unknown
  deriving DecidableEq, Repr

/-- The binding's declared access: write-only, read-write, or anything else (read). -/
inductive Acc where
  | read | write | readWrite
  deriving DecidableEq, Repr

/-- The output side of a binding the kernel may write, as a later snapshot shows it: NaN and
Inf counts among the elements whose bits changed, the first such element's bits after and
before the launch (before: none without an exact snapshot), and where it was seen. -/
structure Out where
  nan : Nat
  inf : Nat
  new : Option UInt64
  old : Option UInt64
  via : String
  deriving Repr

/-- One binding of a launch (`nan._observe`): NaN and Inf counts of its exact snapshot before
the launch (zero when not read or not exact) and its output (none when not seen). -/
structure Bind where
  index : Nat
  elem : Elem
  acc : Acc
  exact : Bool
  inNan : Nat
  inInf : Nat
  out : Option Out
  deriving Repr

/-- A launch: its sequence number, why it is not judged (Apple code, no AIR), its bindings. -/
structure Launch where
  seq : Nat
  skip : Option String
  binds : List Bind
  deriving Repr

def Elem.name : Elem → String
  | .float .half => "half" | .float .bfloat => "bfloat" | .float .double => "double"
  | .float .float => "float"
  | .packed pk => pk.name
  | .int => "int" | .param => "param" | .unknown => "unknown"

/-- The judgement of one launch: the outputs holding NaN or Inf (index, type, NaN count, Inf count, where seen),
why the inputs are not clean, the inputs holding NaN or Inf. -/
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
/-- The first changed NaN/Inf element is one: NaN or infinite in format `k`, and changed. -/
def witnessOk (k : FKind) (o : Out) : Bool :=
  match o.new with
  | some w => w.toNat < 2 ^ k.bits && (isNaN k w || isInf k w) && o.old != some w
  | none => false

/-- The first changed NaN/Inf element is one in packed format `pk` (`w < 256`), and changed. -/
def witnessOkPacked (pk : PFKind) (o : Out) : Bool :=
  match o.new with
  | some w => w.toNat < 256 && (pk.isNaN w || pk.isInf w) && o.old != some w
  | none => false

/-- The output a binding adds; an error when its first changed NaN/Inf element is not one. -/
def outsOf (b : Bind) : Except String (List (Nat × String × Nat × Nat × String)) :=
  match b.elem, b.out with
  | .float k, some o =>
    if b.acc == .read || o.nan + o.inf == 0 then pure []
    else if witnessOk k o then pure [(b.index, b.elem.name, o.nan, o.inf, o.via)]
    else throw s!"binding {b.index}: the first changed NaN/Inf element is not NaN or Inf"
  | .packed pk, some o =>
    if b.acc == .read || o.nan + o.inf == 0 then pure []
    else if witnessOkPacked pk o then pure [(b.index, b.elem.name, o.nan, o.inf, o.via)]
    else throw s!"binding {b.index}: the first changed NaN/Inf element is not NaN or Inf"
  | _, _ => pure []

def judge : List Bind → Except String Judge
  | [] => pure ⟨[], [], []⟩
  | b :: bs => do
    let o ← outsOf b
    let j ← judge bs
    pure ⟨o ++ j.outputs, badOf b ++ j.bad, nanInOf b ++ j.nanIn⟩

/-- The scan's state: launches judged, the first launch with NaN/Inf in an output that is not
the origin, the first with NaN/Inf in an exact input (sequence number and judgement). -/
structure St where
  judged : Nat
  firstOut : Option (Nat × Judge)
  firstIn : Option (Nat × Judge)

/-- `nan.dispatch_origin`'s loop over one process image's launches, in recording order; it
stops at the origin. -/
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

/-- The answer for an image: the scan, the first-input launch dropped unless before the origin. -/
def origin (ls : List Launch) : Except String (St × Option (Nat × Judge)) := do
  let (st, o) ← scan ⟨0, none, none⟩ ls
  let fi := match st.firstIn, o with
    | some (s, _), some (s', _) => if s ≥ s' then none else st.firstIn
    | x, _ => x
  return ({ st with firstIn := fi }, o)

end AIRLean.Nan
