import AIRLean.Sem.Ops

/-! Per-thread witness trace for `airlean explain`. -/

namespace AIRLean.Sem

structure WitTrace where
  tg : Dim3
  lid : Dim3
  last : Nat
  kind : String := ""
  line : Nat := 0
  late : Array Nat := #[]
  steps : Array (Nat × Option Val) := #[]
  pend : Option (Nat × Nat × Nat) := none
  hit : Bool := false
  cur : Bool := false
  n0 : Nat := 0
  deriving Inhabited

namespace WitTrace

def isWit (w : WitTrace) (tg lid : Dim3) : Bool := w.tg == tg && w.lid == lid

def stops (w : WitTrace) (kind : String) (line : Nat) (tg lid : Dim3) : Bool :=
  !w.hit && w.kind == kind && w.line == line && w.isWit tg lid

def commit (w : WitTrace) (v : Option Val) : WitTrace :=
  match w.pend with
  | none => w
  | some (line, _, _) =>
    let s := w.steps.push (line, v)
    { w with steps := if s.size > w.last then s.extract (s.size - w.last) s.size else s, pend := none }

def found (w : WitTrace) (drop : Bool) : WitTrace :=
  { w with hit := true, pend := if drop then none else w.pend }

def segment (w : WitTrace) : WitTrace :=
  { w with pend := w.pend.map fun (l, r, _) => (l, r, 0) }

end WitTrace
end AIRLean.Sem
