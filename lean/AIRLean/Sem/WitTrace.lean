import AIRLean.Sem.Ops

/-!
# The trace of one thread in the finder's run (`airlean explain`)

`airlean explain` prints the last instructions a finding's witness thread ran before the finding,
with the value each produced. The finder (`Sem.Finder`) keeps that trace when the case asks for
it (`LeanEval`, case key `trace`): the thread, how many steps to keep, and the finding (kind and
line) it stops at, as the interpreter's hooked run did (`explain.run_hooked`, now
tests/explain_reference.py).

A step is held back (`pend`) until the thread's next step: a step that made the finding is not
in the trace (the interpreter reported it inside the instruction, before its hook ran), and the
value of a load or an atomic arrives with the scheduler's answer, so it is read from the
register at the next step. A collective, a barrier and a call of a defined function give no
value: the interpreter's thread waited there. The trace explains a finding; it never changes
one.
-/

namespace AIRLean.Sem

structure WitTrace where
  /-- The thread: threadgroup and position in it. -/
  tg : Dim3
  lid : Dim3
  /-- Steps kept (the last ones). -/
  last : Nat
  /-- The finding that ends the run: kind and line (`""`: none). -/
  kind : String := ""
  line : Nat := 0
  /-- Allocations whose uninitialised reads are reported at the end of the threadgroup
  (threadgroup memory, `Run.tgUninit`): such a finding stops the trace only there. -/
  late : Array Nat := #[]
  /-- The steps: AIR line and the value made, if any. -/
  steps : Array (Nat × Option Val) := #[]
  /-- The last step not in `steps` yet: its line, the register its value is read from at the
  thread's next step (0: none), and how many findings of the thread's run came before it. -/
  pend : Option (Nat × Nat × Nat) := none
  /-- The finding happened: the trace is complete. -/
  hit : Bool := false
  /-- The step running is the thread's, and the findings of its run before it (set at the
  step's start, `Finder.fnext`). -/
  cur : Bool := false
  n0 : Nat := 0
  deriving Inhabited

namespace WitTrace

def isWit (w : WitTrace) (tg lid : Dim3) : Bool := w.tg == tg && w.lid == lid

/-- Does a finding of this kind, line and witness end the trace? -/
def stops (w : WitTrace) (kind : String) (line : Nat) (tg lid : Dim3) : Bool :=
  !w.hit && w.kind == kind && w.line == line && w.isWit tg lid

/-- `pend` into the steps, its value `v`. -/
def commit (w : WitTrace) (v : Option Val) : WitTrace :=
  match w.pend with
  | none => w
  | some (line, _, _) =>
    let s := w.steps.push (line, v)
    { w with steps := if s.size > w.last then s.extract (s.size - w.last) s.size else s,
             pend := none }

/-- The finding happened; `drop`: in the pending step. -/
def found (w : WitTrace) (drop : Bool) : WitTrace :=
  { w with hit := true, pend := if drop then none else w.pend }

/-- A new run of the thread (the finder's `act`): its findings start at 0. -/
def segment (w : WitTrace) : WitTrace :=
  { w with pend := w.pend.map fun (l, r, _) => (l, r, 0) }

end WitTrace

end AIRLean.Sem
