import AIRLean.Symb.Formula
import AIRLean.Sem.Concrete
import AIRLean.Sem.MonitorCore

/-!
# Symbolic evaluation of one thread

Stage C (`airlean/symb`) finds a candidate fault and a witness thread with its search; Lean must prove
that at that thread the fault happens for every value of the data the analysis does not know.
`SymEval` builds the formula of that claim from the AIR itself: it runs the witness thread with
the evaluator's prepared program (`Sem.Eval`) and primitives (`Ops`), keeping integers that
depend on unknown data as nodes of a bit-vector formula (`Symb.Formula`).

**The concrete side** (`drive`): one thread runs under `Eval.step` with `Prog.yieldShared`, so
its private memory is the ops' state and every access to shared memory is an event that the
rest of the launch answers (`Env`, `react`):
* a load of known bytes (recorded, and never written in the launch: `Env.known`) reads them;
  any other load of a shared allocation (out of bounds too: the interpreter reports it and goes
  on), and a SIMD-group collective, returns any value of its type (the oracle `ans`, one answer
  after another);
* an in-bounds store continues, unless it writes known bytes or stores poison;
* barriers and fences continue;
* an out-of-bounds store, and everything else, ends the run;
* an approximate instruction (`Ops.approx`: transcendentals, fast math) returns any float (the
  oracle `fa`, by step number).
`drive ... = true` says the thread reaches the claimed fault (`Target.hit`) within the fuel.

**The symbolic side** (`sstep`, `run`, `formula`): the same steps on registers that are known
values, integers given by a formula node (`SV.int`), or floats of unknown value (`SV.flt`).
Unknown loads and collectives create input nodes. A branch, switch or select on an unknown
condition, a division by an unknown divisor or a shift by an unknown amount follows the way the
run goes when every input is 0 (the guide) and records the condition as an assumption; the claim
is that the assumptions and the fault condition hold for every input. Anything else (an unknown
address, an unknown value stored to private memory, calls of defined functions, atomics, floats
computed from unknown values beyond `fadd`..`frem`, `fneg` and copies, an undef operand) stops
the run: `unsupported`.

`SymEvalProof`'s `formula_sound`: if the formula holds for every input, `drive` hits the fault
for every oracle; `concrete_sound_of_check_opt` / `concrete_sound_of_opt_imm` (and
`concrete_sound_of_check`) for the interpreter's primitives and `Symb.solve`'s checked proof or
constant-true short-circuit.
-/

namespace AIRLean.Symb.SymEval
open AIRLean.IR AIRLean.Sem AIRLean.Sem.Eval
open AIRLean.Sem.Int (u64)

/-! ## The thread's environment and the claim -/

/-- What the rest of the launch is to one thread. -/
structure Env where
  /-- The size of shared allocation `a` (`none`: an allocation the thread may not access). -/
  size : Nat → Option Nat
  /-- The bytes a value of type `t` occupies in memory. -/
  bytes : Ty → Nat
  /-- The value a load of type `t` at `q` reads when every byte it reads is known. -/
  known : Ty → Ptr → Option Val
  /-- Allocation `a` holds known bytes (the thread must not write it). -/
  fixed : Nat → Bool
  /-- The module's type layout (for symbolic GEP and type resolution). -/
  layout : Layout := {}

def Env.inb (E : Env) (t : Ty) (q : Ptr) : Bool :=
  match E.size q.alloc with
  | some n => decide (0 ≤ q.off) && decide (q.off + E.bytes t ≤ n)
  | none => false

/-- What a load reads when it is known: in bounds, of known bytes. -/
def Env.read (E : Env) (t : Ty) (q : Ptr) : Option Val :=
  if E.inb t q && E.fixed q.alloc then E.known t q else none

def Env.oob (E : Env) (t : Ty) (q : Ptr) : Bool :=
  match E.size q.alloc with
  | some n => decide (q.off < 0) || decide ((n : Int) < q.off + E.bytes t)
  | none => false

inductive Kind where
  | read | write | div | ovf
  deriving DecidableEq, Repr

/-- The finding: its kind and line. -/
structure Target where
  kind : Kind
  line : Nat

def kindOf : Fault → Option Kind
  | .oob _ _ _ _ w | .nullDeref w | .dead _ w => some (if w then .write else .read)
  | .constWrite .. => some .write
  | .divByZero | .divOverflow => some .div
  | .poisonUse _ => some .ovf
  | _ => none

/-- The event is the claimed fault. -/
def Target.hit (tgt : Target) (E : Env) : ThreadEvent → Bool
  | .fault f l =>
    match kindOf f with
    | some k => l == tgt.line && k == tgt.kind
    | none => false
  | .load ty (.ptr _ q) _ l => l == tgt.line && tgt.kind == .read && E.oob ty q
  | .store ty _ (.ptr _ q) _ l => l == tgt.line && tgt.kind == .write && E.oob ty q
  | _ => false

/-- An oracle's answer as a value of type `ty`, consuming one or more entries of `ans` from `j`. -/
def answerF (L : Layout) (ans : Nat → UInt64) : Nat → Ty → Nat → Option (Val × Nat)
  | 0, _, _ => none
  | fuel + 1, ty, j =>
    match L.resolve ty with
    | .int w => if 0 < w ∧ w ≤ 64 then some (.int w (ans j &&& mask w), j + 1) else none
    | .float k => some (.flt k (ans j), j + 1)
    | .vec n elem => do
      let (es, j') ← goRep fuel elem n j #[]
      pure (.vec es, j')
    | .arr n elem => do
      let (es, j') ← goRep fuel elem n j #[]
      pure (.agg es, j')
    | .struct fs _ => do
      let (es, j') ← goList fuel fs j #[]
      pure (.agg es, j')
    | _ => none
where
  goRep (fuel : Nat) (elem : Ty) : Nat → Nat → Array Val → Option (Array Val × Nat)
    | 0, j, acc => some (acc, j)
    | n + 1, j, acc => do
      let (v, j') ← answerF L ans fuel elem j
      goRep fuel elem n j' (acc.push v)
  goList (fuel : Nat) : List Ty → Nat → Array Val → Option (Array Val × Nat)
    | [], j, acc => some (acc, j)
    | t :: ts, j, acc => do
      let (v, j') ← answerF L ans fuel t j
      goList fuel ts j' (acc.push v)

def answerFuel : Nat := 16

def answer (L : Layout) (ty : Ty) (ans : Nat → UInt64) (j : Nat) : Option (Val × Nat) :=
  answerF L ans answerFuel ty j

def poisoned : Val → Bool
  | .poison _ => true
  | .vec es => es.attach.any fun ⟨e, _⟩ => poisoned e
  | .agg es => es.attach.any fun ⟨e, _⟩ => poisoned e
  | _ => false

def valHasUndef : Val → Bool
  | .undef _ => true
  | .vec es => es.attach.any fun ⟨e, _⟩ => valHasUndef e
  | .agg es => es.attach.any fun ⟨e, _⟩ => valHasUndef e
  | _ => false

/-! ## The concrete side -/

def nh : Hook Unit := fun _ _ _ _ => ()

/-- The instruction at the thread's pc. -/
def insAt (p : Eval.Prog) (fn pc : Nat) : PI := (p.fns.getD fn default).code.getD pc default

def approxIns (ins : PI) : Bool := ins.note &&& noteApprox != 0

/-- An approximate instruction's scalar float result is `.flt k x`, any `x`.
Non-scalar-float approximate results fail closed (`none`). -/
def havoc (ins : PI) (x : UInt64) (t : Thread) : Option Thread :=
  if approxIns ins then
    match t.regs[ins.dst]? with
    | some (.flt k _) => some { t with regs := t.regs.setIfInBounds ins.dst (.flt k x) }
    | _ => none
  else some t

inductive CS (σ : Type) where
  | cont (t : Thread) (m : σ) (j : Nat)
  | stop (hit : Bool)

section
variable {σ : Type} (ops : Ops σ) (p : Eval.Prog) (E : Env) (tgt : Target) (ans fa : Nat → UInt64)

/-- The launch's answer to an event; `j` answers of `ans` were used. -/
def react (e : ThreadEvent) (t : Thread) (m : σ) (j : Nat) : CS σ :=
  if tgt.hit E e then .stop true else
  match e with
  | .load ty (.ptr _ q) _ _ =>
    if (E.size q.alloc).isNone then .stop false else
    match E.read ty q with
    | some v => .cont (resume t (some v)) m j
    | none => match answer E.layout ty ans j with
      | some (v, j') => .cont (resume t (some v)) m j'
      | none => .stop false
  | .store ty v (.ptr _ q) _ _ =>
    if E.inb ty q && !E.fixed q.alloc && !poisoned v then .cont (resume t none) m j
    else .stop false
  | .barrier .. | .fence .. => .cont (resume t none) m j
  | .simd _ ty .. => match answer E.layout ty ans j with
    | some (v, j') => .cont (resume t (some v)) m j'
    | none => .stop false
  | _ => .stop false

def cstep (t : Thread) (m : σ) (j : Nat) : CS σ :=
  match step ops p nh t m () with
  | .next t' m' _ =>
    match havoc (insAt p t.fn t.pc) (fa t.steps) t' with
    | some t'' => .cont t'' m' j
    | none => .stop false
  | .stop e t' m' _ => react E tgt ans e t' m' j

/-- Does the thread reach the fault within `n` steps? -/
def drive : Nat → Thread → σ → Nat → Bool
  | 0, _, _, _ => false
  | n + 1, t, m, j => match cstep ops p E tgt ans fa t m j with
    | .cont t m j => drive n t m j
    | .stop b => b

end

/-! ## Symbolic registers and the formula -/

/-- A register: a known value, a `w`-bit integer given by a formula operand, an unknown float,
a pointer with known allocation and symbolic 64-bit signed offset delta, or a vector/aggregate
whose elements may be symbolic. -/
inductive SV where
  | conc (v : Val)
  | int (w : Nat) (a : Arg)
  | flt (k : FKind)
  | ptr (as : AddrSpace) (alloc : Nat) (baseOff : Int) (off : Arg)
  | vec (es : Array SV)
  | agg (es : Array SV)
  deriving Inhabited

/-- One saved call frame on the symbolic thread's call stack. -/
structure SFrame where
  fn : Nat
  pc : Nat
  regs : Array SV
  allocs : List Val
  dst : Nat

/-- A symbolic value stored in thread-private `alloca` memory at `(alloc, off)`.
`val = none` marks a partially overwritten byte range whose concrete bytes may differ from `m`. -/
structure SSlot where
  alloc : Nat
  off : Int
  size : Nat
  ty : Ty
  val : Option SV
  deriving Inhabited

def SSlot.overlaps (alloc : Nat) (off : Int) (sz : Nat) (sl : SSlot) : Bool :=
  sl.alloc == alloc && !(off + sz ≤ sl.off || sl.off + sl.size ≤ off)

def SSlot.coveredBy (alloc : Nat) (off : Int) (sz : Nat) (sl : SSlot) : Bool :=
  sl.alloc == alloc && off ≤ sl.off && sl.off + sl.size ≤ off + sz

def updateSlots (alloc : Nat) (off : Int) (sz : Nat) (sm : List SSlot) : List SSlot :=
  sm.filterMap fun sl =>
    if SSlot.coveredBy alloc off sz sl then none
    else if SSlot.overlaps alloc off sz sl then some { sl with val := none }
    else some sl

/-- A thread with symbolic registers, call stack and private-memory symbolic overlay. -/
structure SThread where
  ctx : ThreadCtx
  fn : Nat
  pc : Nat
  regs : Array SV
  allocs : List Val
  dst : Nat
  stack : List SFrame
  depth : Nat
  steps : Nat
  notes : UInt8
  pending : Nat
  sm : List SSlot := []

def SThread.ofThread (t : Thread) : SThread :=
  ⟨t.ctx, t.fn, t.pc, t.regs.map .conc, t.allocs, t.dst, [], t.depth, t.steps, t.notes, t.pending, []⟩

/-- The formula so far: its nodes, their values when every input is 0 (the guide), the
assumptions (1-bit operands) and the input node of each oracle answer. -/
structure B where
  nodes : Array Node := #[]
  guide : Array PBV := #[]
  path : Array Arg := #[]
  vars : Array Nat := #[]

def B.node (b : B) (n : Node) : B × Arg :=
  ({ b with nodes := b.nodes.push n,
            guide := b.guide.push ⟨n.sem b.nodes.size (fun _ => 0) (getA b.guide)⟩ },
   .node b.nodes.size)

def B.assume (b : B) (c : Arg) : B := { b with path := b.path.push c }

/-- A new input of width `w`: the next oracle answer. -/
def B.fresh (b : B) (w : Nat) : B × Arg :=
  let (b', a) := b.node { op := .var, w }
  ({ b' with vars := b'.vars.push b.nodes.size }, a)

/-- The guide's bit of a 1-bit operand. -/
def B.bit (b : B) (a : Arg) : Bool := (a.val (getA b.guide) 1).getLsbD 0

def B.val (b : B) (w : Nat) (a : Arg) : BitVec w := a.val (getA b.guide) w

def sfetch (regs : Array SV) : Opnd → SV
  | .reg i => regs.getD i (.conc unset)
  | .const v => .conc v

/-- An operand as a `w`-bit formula operand. -/
def intArg (w : Nat) : SV → Option Arg
  | .int w' a => if w' = w then some a else none
  | .conc (.int w' x) => if w' = w ∧ x.toNat < 2 ^ w then some (.imm x.toNat) else none
  | _ => none

def SV.width : SV → Option Nat
  | .int w _ => some w
  | .conc (.int w _) => some w
  | _ => none

def SV.isConc : SV → Bool
  | .conc _ => true
  | _ => false

def SV.val : SV → Val
  | .conc v => v
  | _ => unset

/-- A float operand of format `k`. -/
def SV.isFlt (k : FKind) : SV → Bool
  | .flt k' => k' == k
  | .conc (.flt k' _) => k' == k
  | _ => false

def SV.poisoned : SV → Bool
  | .conc v => AIRLean.Symb.SymEval.poisoned v
  | .vec es => es.attach.any fun ⟨e, _⟩ => e.poisoned
  | .agg es => es.attach.any fun ⟨e, _⟩ => e.poisoned
  | _ => false

def SV.unset : SV → Bool
  | .conc v => isUnset v
  | _ => false

def SV.asVec : SV → Option (Array SV)
  | .vec es => some es
  | .conc (.vec vs) => some (vs.map .conc)
  | _ => none

def SV.asAgg : SV → Option (Array SV)
  | .agg es => some es
  | .conc (.agg vs) => some (vs.map .conc)
  | _ => none

def SV.hasUndef : SV → Bool
  | .conc v => valHasUndef v
  | .vec es => es.attach.any fun ⟨e, _⟩ => e.hasUndef
  | .agg es => es.attach.any fun ⟨e, _⟩ => e.hasUndef
  | _ => false

def SV.isPoison : SV → Bool
  | .conc (.poison _) => true
  | _ => false

/-! ## Instructions that compute a value from their operands -/

/-- The result of such an instruction: `Eval.step` puts `r` (notes `n`) or faults with `f`. -/
inductive PV where
  | put (r : R Val) (n : UInt8)
  | fault (f : Fault)

/-- The operands of the value instructions (`none` for the others). -/
def pureOpnds : POp → Option (Array Opnd)
  | .ibin _ _ _ a b | .icmp _ _ a b | .fbin _ _ _ a b | .fcmp _ _ _ a b => some #[a, b]
  | .fneg _ _ a | .freeze a | .cast _ _ _ _ a _ | .extractvalue a _ => some #[a]
  | .select c a b _ => some #[c, a, b]
  | .gep _ _ base idx _ => some (#[base] ++ idx)
  | .extractelement v i _ => some #[v, i]
  | .insertelement v e i _ => some #[v, e, i]
  | .shufflevector a b _ _ | .insertvalue a b _ => some #[a, b]
  | _ => none

/-- `Eval.step` on a value instruction, with `f` fetching the operands, `put` and `fault` the
step's results (`SymEvalProof.step_pure`). -/
def pvK {σ β : Type} (ops : Ops σ) (put : R Val → UInt8 → β) (fault : Fault → β)
    (f : Opnd → Val) :
    POp → β
  | .ibin op fl lane a b =>
    let x := f a
    let y := f b
    match x, y with
    | .int .., .int .. => put (ops.ibin op fl lane x y) 0
    | _, _ => if isUnset x || isUnset y then fault (.unsupported "use of a local before its definition")
      else put (lift2 (ibinLane ops op fl lane) x y) (undefNote (hasUndef x || hasUndef y))
  | .icmp pr lane a b =>
    let x := f a
    let y := f b
    match x, y with
    | .int .., .int .. => put (ops.icmp pr lane x y) 0
    | _, _ => if isUnset x || isUnset y then fault (.unsupported "use of a local before its definition")
      else put (lift2 (icmpLane ops pr lane) x y) (undefNote (hasUndef x || hasUndef y))
  | .fbin op fl k a b =>
    let x := f a
    let y := f b
    match x, y with
    | .flt .., .flt .. => put (ops.fbin op fl k x y) 0
    | _, _ => if isUnset x || isUnset y then fault (.unsupported "use of a local before its definition")
      else put (lift2 (fbinLane ops op fl k) x y) (undefNote (hasUndef x || hasUndef y))
  | .fcmp pr fl k a b =>
    let x := f a
    let y := f b
    if isUnset x || isUnset y then fault (.unsupported "use of a local before its definition")
    else put (lift2 (fcmpLane ops pr fl k) x y) (undefNote (hasUndef x || hasUndef y))
  | .fneg fl k a =>
    let x := f a
    if isUnset x then fault (.unsupported "use of a local before its definition")
    else put (lift1 (fun v => match v with
      | .poison _ => pure (.poison (.float k))
      | _ => ops.fneg fl k (choose v)) x) (undefNote (hasUndef x))
  | .freeze a =>
    let x := f a
    if isUnset x then fault (.unsupported "use of a local before its definition")
    else put (freezeVal x) (undefNote (hasPoisonOrUndef x))
  | .select c a b pz =>
    let cv := f c
    if isUnset cv then fault (.unsupported "use of a local before its definition")
    else put (selectVal cv (f a) (f b) pz) (undefNote (hasUndef cv))
  | .cast op fl src dst a pz =>
    let x := f a
    if isUnset x then fault (.unsupported "use of a local before its definition")
    else put (castVal ops op fl src dst pz x) (undefNote (hasUndef x))
  | .gep srcTy fl base idx pz =>
    let b := f base
    let is := idx.map f
    if isUnset b || is.any isUnset then fault (.unsupported "use of a local before its definition")
    else if isPoison b || is.any isPoison then put (pure pz) 0
    else match b with
      | .undef _ =>
        if is.any hasPoison then put (ops.gep srcTy fl b (is.map choose)) (undefNote (is.any hasUndef))
        else put (pure (undefOf pz)) 0
      | _ => put (ops.gep srcTy fl b (is.map choose)) (undefNote (is.any hasUndef))
  | .extractelement v i pz =>
    match f v, f i with
    | .vec es, iv => match iv with
      | .poison _ => put (pure pz) 0
      | _ => match indexOf iv with
        | some k => put (pure (es.getD k pz)) (undefNote (hasUndef iv))
        | none => fault (.unsupported "extractelement index")
    | _, _ => fault (.unsupported "extractelement of a non-vector")
  | .insertelement v e i pz =>
    let vv := f v
    let ev := f e
    let iv := f i
    if isUnset vv || isUnset ev || isUnset iv then
      fault (.unsupported "use of a local before its definition")
    else match vv with
    | .vec es => match iv with
      | .poison _ => put (pure pz) 0
      | _ => match indexOf iv with
        | some k => put (pure (if k < es.size then .vec (es.set! k ev) else pz))
            (undefNote (hasUndef iv))
        | none => fault (.unsupported "insertelement index")
    | _ => fault (.unsupported "insertelement into a non-vector")
  | .shufflevector a b mask ud =>
    match f a, f b with
    | .vec as, .vec bs =>
      match shuffleVal as bs mask ud with
      | some v => put (pure v) 0
      | none => fault (.unsupported "shufflevector mask out of range")
    | _, _ => fault (.unsupported "shufflevector of non-vectors")
  | .extractvalue a idx => put (extractVal (f a) idx) 0
  | .insertvalue a e idx =>
    let av := f a
    let ev := f e
    if isUnset av || isUnset ev then fault (.unsupported "use of a local before its definition")
    else put (insertVal av idx ev) 0
  | _ => fault (.unsupported "not a value instruction")

/-- `pvK` as data. -/
def pv {σ : Type} (ops : Ops σ) (f : Opnd → Val) : POp → PV := pvK ops .put .fault f

/-! ## One symbolic step -/

inductive SOut (σ : Type) where
  | next (s : SThread) (m : σ) (b : B)
  /-- The claimed fault, under the assumptions of `b` and the condition `c`. -/
  | hit (b : B) (c : Arg)
  | stop (why : String)

def SThread.withRegs (s : SThread) (regs : Array SV) : SThread := { s with regs }

/-- `havoc` on symbolic registers, failing closed (`none`) on non-scalar-float approximate results. -/
def havocS (ins : PI) (s : SThread) : Option SThread :=
  if approxIns ins then
    match s.regs[ins.dst]? with
    | some (.conc (.flt k _)) | some (.flt k) => some (s.withRegs (s.regs.setIfInBounds ins.dst (.flt k)))
    | _ => none
  else some s

/-- Apply `havocS` to the next state, failing closed on non-scalar-float approximate results. -/
def snext {σ : Type} (ins : PI) (s : SThread) (m : σ) (b : B) : SOut σ :=
  match havocS ins s with
  | some s' => .next s' m b
  | none => .stop "approximate non-scalar-float result"

def swriteAll (regs : Array SV) (vs : List (Nat × SV)) : Array SV :=
  vs.foldl (fun r dv => r.setIfInBounds dv.1 dv.2) regs

/-- Phi moves (`Eval.applyMoves`). -/
def sApplyMoves (regs : Array SV) (ms : List (Nat × Opnd)) : Array SV :=
  swriteAll regs (ms.map fun ds => (ds.1, sfetch regs ds.2))

def intMinArg (w : Nat) : Arg := .imm (2 ^ (w - 1))
def onesArg (w : Nat) : Arg := .imm (2 ^ w - 1)

section
variable {σ : Type} (ops : Ops σ) (p : Eval.Prog) (E : Env) (tgt : Target)

/-- Instruction `ins` of `s` stops with fault `f`. -/
def sfault (ins : PI) (b : B) (f : Fault) : SOut σ :=
  if tgt.hit E (.fault f ins.line) then .hit b (.imm 1) else .stop s!"fault at line {ins.line}"

/-- After a value instruction: `v` in the result register (`Eval.step`'s `put`). -/
def sput (ins : PI) (s : SThread) (m : σ) (b : B) (v : SV) (n : UInt8) : SOut σ :=
  if (n ||| ins.note) &&& noteUndef != 0 then .stop "undef operand" else
  snext ins { s with
    pc := s.pc + 1, regs := s.regs.setIfInBounds ins.dst v, steps := s.steps + 1,
    notes := s.notes ||| (n ||| ins.note) } m b

/-- A jump along edge `e`. -/
def sjump (ins : PI) (s : SThread) (m : σ) (b : B) (e : Edge) : SOut σ :=
  snext ins { s with
    pc := e.pc, regs := sApplyMoves s.regs e.moves, steps := s.steps + 1 } m b

/-- Continue after an event the launch answers with `v` (`none`: no answer). -/
def sresume (s : SThread) (m : σ) (b : B) (ins : PI) (v : Option SV) : SOut σ :=
  let regs := match v with
    | some x => s.regs.setIfInBounds ins.dst x
    | none => s.regs
  .next { s with pc := s.pc + 1, regs, steps := s.steps + 1, pending := 0 } m b

/-- The answer of the oracle as a register of type `ty`, consuming the same number of inputs as
`answer`. -/
def sanswerF (L : Layout) : Nat → Ty → B → Option (B × SV)
  | 0, _, _ => none
  | fuel + 1, ty, b =>
    match L.resolve ty with
    | .int w => if 0 < w ∧ w ≤ 64 then
        let (b, a) := b.fresh w
        some (b, .int w a)
      else none
    | .float k => some ((b.fresh 64).1, .flt k)
    | .vec n elem => do
      let (b', es) ← goRep fuel elem n b #[]
      pure (b', .vec es)
    | .arr n elem => do
      let (b', es) ← goRep fuel elem n b #[]
      pure (b', .agg es)
    | .struct fs _ => do
      let (b', es) ← goList fuel fs b #[]
      pure (b', .agg es)
    | _ => none
where
  goRep (fuel : Nat) (elem : Ty) : Nat → B → Array SV → Option (B × Array SV)
    | 0, b, acc => some (b, acc)
    | n + 1, b, acc => do
      let (b', v) ← sanswerF L fuel elem b
      goRep fuel elem n b' (acc.push v)
  goList (fuel : Nat) : List Ty → B → Array SV → Option (B × Array SV)
    | [], b, acc => some (b, acc)
    | t :: ts, b, acc => do
      let (b', v) ← sanswerF L fuel t b
      goList fuel ts b' (acc.push v)

def sanswer (L : Layout) (ty : Ty) (b : B) : Option (B × SV) :=
  sanswerF L answerFuel ty b

/-! ## Overflow and bounds predicates on `B` -/

/-- `x + y` overflows `w`-bit unsigned arithmetic (`(x + y) <u x`). -/
def B.uaddOvf (b : B) (w : Nat) (xa ya : Arg) : B × Arg :=
  let (b, s) := b.node { op := .add, w, a := xa, b := ya }
  b.node { op := .ult, w := 1, aw := w, a := s, b := xa }

/-- `x - y` underflows `w`-bit unsigned arithmetic (`x <u y`). -/
def B.usubOvf (b : B) (w : Nat) (xa ya : Arg) : B × Arg :=
  b.node { op := .ult, w := 1, aw := w, a := xa, b := ya }

/-- `x + y` overflows `w`-bit signed arithmetic (`sext(w+1, x) + sext(w+1, y) ≠ sext(w+1, x + y)`). -/
def B.saddOvf (b : B) (w : Nat) (xa ya : Arg) : B × Arg :=
  let (b, sx) := b.node { op := .sext, w := w + 1, aw := w, a := xa }
  let (b, sy) := b.node { op := .sext, w := w + 1, aw := w, a := ya }
  let (b, s1) := b.node { op := .add, w := w + 1, a := sx, b := sy }
  let (b, s0) := b.node { op := .add, w, a := xa, b := ya }
  let (b, se) := b.node { op := .sext, w := w + 1, aw := w, a := s0 }
  let (b, eq) := b.node { op := .eq, w := 1, aw := w + 1, a := s1, b := se }
  b.node { op := .not, w := 1, a := eq }

/-- `x - y` overflows `w`-bit signed arithmetic (`sext(w+1, x) - sext(w+1, y) ≠ sext(w+1, x - y)`). -/
def B.ssubOvf (b : B) (w : Nat) (xa ya : Arg) : B × Arg :=
  let (b, sx) := b.node { op := .sext, w := w + 1, aw := w, a := xa }
  let (b, sy) := b.node { op := .sext, w := w + 1, aw := w, a := ya }
  let (b, d1) := b.node { op := .sub, w := w + 1, a := sx, b := sy }
  let (b, d0) := b.node { op := .sub, w, a := xa, b := ya }
  let (b, se) := b.node { op := .sext, w := w + 1, aw := w, a := d0 }
  let (b, eq) := b.node { op := .eq, w := 1, aw := w + 1, a := d1, b := se }
  b.node { op := .not, w := 1, a := eq }

/-- `x * y` overflows `w`-bit unsigned arithmetic (high `w` bits of `2w`-bit product non-zero). -/
def B.umulOvf (b : B) (w : Nat) (xa ya : Arg) : B × Arg :=
  let (b, zx) := b.node { op := .zext, w := 2 * w, aw := w, a := xa }
  let (b, zy) := b.node { op := .zext, w := 2 * w, aw := w, a := ya }
  let (b, p) := b.node { op := .mul, w := 2 * w, a := zx, b := zy }
  let (b, hi) := b.node { op := .extract w, w, aw := 2 * w, a := p }
  let (b, z) := b.node { op := .eq, w := 1, aw := w, a := hi, b := .imm 0 }
  b.node { op := .not, w := 1, a := z }

/-- `x * y` overflows `w`-bit signed arithmetic (`sext(2w, x) * sext(2w, y) ≠ sext(2w, x * y)`). -/
def B.smulOvf (b : B) (w : Nat) (xa ya : Arg) : B × Arg :=
  let (b, sx) := b.node { op := .sext, w := 2 * w, aw := w, a := xa }
  let (b, sy) := b.node { op := .sext, w := 2 * w, aw := w, a := ya }
  let (b, p) := b.node { op := .mul, w := 2 * w, a := sx, b := sy }
  let (b, p0) := b.node { op := .mul, w, a := xa, b := ya }
  let (b, se) := b.node { op := .sext, w := 2 * w, aw := w, a := p0 }
  let (b, eq) := b.node { op := .eq, w := 1, aw := 2 * w, a := p, b := se }
  b.node { op := .not, w := 1, a := eq }

/-- Combine optional signed/unsigned overflow checks for `nsw`/`nuw`. -/
def B.flagOvf (b : B) (nsw nuw : Bool) (mkS mkU : B → B × Arg) : Option (B × Arg) :=
  match nsw, nuw with
  | false, false => none
  | true, false => some (mkS b)
  | false, true => some (mkU b)
  | true, true =>
    let (b, s) := mkS b
    let (b, u) := mkU b
    some (b.node { op := .or, w := 1, a := s, b := u })

/-- Exact 66-bit signed out-of-bounds predicate for `baseOff + off.toInt` with access size `sz`
against allocation size `n`. -/
def B.oob66 (b : B) (baseOff : Int) (off : Arg) (n sz : Nat) : Option (B × Arg) :=
  if -(2 ^ 62 : Int) ≤ baseOff ∧ baseOff ≤ 2 ^ 62 ∧ n < 2 ^ 62 ∧ sz < 2 ^ 62 then
    let (b, off66) := b.node { op := .sext, w := 66, aw := 64, a := off }
    let baseImm : Nat := (BitVec.ofInt 66 baseOff).toNat
    let (b, pos) := b.node { op := .add, w := 66, a := .imm baseImm, b := off66 }
    let (b, posEnd) := b.node { op := .add, w := 66, a := pos, b := .imm sz }
    let (b, neg) := b.node { op := .slt, w := 1, aw := 66, a := pos, b := .imm 0 }
    let (b, hi) := b.node { op := .slt, w := 1, aw := 66, a := .imm n, b := posEnd }
    some (b.node { op := .or, w := 1, a := neg, b := hi })
  else none

/-! ## Lane-level symbolic evaluation (shared by scalar and vector instructions) -/

inductive LaneOut where
  | ok (b : B) (v : SV)
  | fault (b : B) (f : Fault)
  | hit (b : B) (c : Arg)
  | stop (why : String)

def finishLane (ins : PI) (s : SThread) (m : σ) : LaneOut → SOut σ
  | .ok b v => sput ins s m b v 0
  | .fault b f => sfault E tgt ins b f
  | .hit b c => .hit b c
  | .stop why => .stop why

/-- Apply a binary lane operation element-wise to two vectors of equal length. -/
def sVecBin (f : B → SV → SV → LaneOut) (b : B) (xs ys : Array SV) : LaneOut :=
  if xs.size != ys.size then .stop "vector operands of different lengths"
  else go 0 b #[]
where
  go (i : Nat) (b : B) (acc : Array SV) : LaneOut :=
    if h : i < xs.size then
      if h2 : i < ys.size then
        match f b xs[i] ys[i] with
        | .ok b' v => go (i + 1) b' (acc.push v)
        | .fault b' flt => .fault b' flt
        | .hit b' c => .hit b' c
        | .stop why => .stop why
      else .stop "vector operands of different lengths"
    else .ok b (.vec acc)
  termination_by xs.size - i

/-- Apply a unary lane operation element-wise to a vector. -/
def sVecUn (f : B → SV → LaneOut) (b : B) (xs : Array SV) : LaneOut :=
  go 0 b #[]
where
  go (i : Nat) (b : B) (acc : Array SV) : LaneOut :=
    if h : i < xs.size then
      match f b xs[i] with
      | .ok b' v => go (i + 1) b' (acc.push v)
      | .fault b' flt => .fault b' flt
      | .hit b' c => .hit b' c
      | .stop why => .stop why
    else .ok b (.vec acc)
  termination_by xs.size - i

/-- Apply a ternary lane operation element-wise to three vectors of equal length. -/
def sVecTer (f : B → SV → SV → SV → LaneOut) (b : B) (cs xs ys : Array SV) : LaneOut :=
  if cs.size != xs.size || xs.size != ys.size then .stop "vector operands of different lengths"
  else go 0 b #[]
where
  go (i : Nat) (b : B) (acc : Array SV) : LaneOut :=
    if h1 : i < cs.size then
      if h2 : i < xs.size then
        if h3 : i < ys.size then
          match f b cs[i] xs[i] ys[i] with
          | .ok b' v => go (i + 1) b' (acc.push v)
          | .fault b' flt => .fault b' flt
          | .hit b' c => .hit b' c
          | .stop why => .stop why
        else .stop "vector operands of different lengths"
      else .stop "vector operands of different lengths"
    else .ok b (.vec acc)
  termination_by cs.size - i

/-- An integer instruction on `w`-bit formula operands (handling `nsw`, `nuw`, `exact`). -/
def sibinWLane (line : Nat) (b : B) (op : BinOp) (fl : Flags) (w : Nat) (xa ya : Arg) : LaneOut :=
  let f := Concrete.intFlags fl
  let simple (o : Symb.Op) (b : B) : LaneOut :=
    let (b, r) := b.node { op := o, w, a := xa, b := ya }
    .ok b (.int w r)
  let checked (o : Symb.Op) (mkS mkU : B → B × Arg) : LaneOut :=
    match b.flagOvf f.nsw f.nuw mkS mkU with
    | none => simple o b
    | some (b, ov) =>
      if b.bit ov then .ok (b.assume ov) (.conc (.poison (.int w)))
      else
        let (b, nov) := b.node { op := .not, w := 1, a := ov }
        simple o (b.assume nov)
  match op with
  | .add => checked .add (fun b => b.saddOvf w xa ya) (fun b => b.uaddOvf w xa ya)
  | .sub => checked .sub (fun b => b.ssubOvf w xa ya) (fun b => b.usubOvf w xa ya)
  | .mul => checked .mul (fun b => b.smulOvf w xa ya) (fun b => b.umulOvf w xa ya)
  | .and => simple .and b
  | .or => simple .or b
  | .xor => simple .xor b
  | .shl | .lshr | .ashr =>
    let (b, c) := b.node { op := .ult, w := 1, aw := w, a := ya, b := .imm w }
    if !b.bit c then
      let (b, nc) := b.node { op := .not, w := 1, a := c }
      .ok (b.assume nc) (.conc (.poison (.int w)))
    else
    let b := b.assume c
    let (b, r) := b.node
      { op := match op with | .shl => .shl | .lshr => .lshr | _ => .ashr, w, a := xa, b := ya }
    let ov? : Option (B × Arg) := match op with
      | .shl =>
        b.flagOvf f.nsw f.nuw
          (fun b =>
            let (b, bk) := b.node { op := .ashr, w, a := r, b := ya }
            let (b, eq) := b.node { op := .eq, w := 1, aw := w, a := bk, b := xa }
            b.node { op := .not, w := 1, a := eq })
          (fun b =>
            let (b, bk) := b.node { op := .lshr, w, a := r, b := ya }
            let (b, eq) := b.node { op := .eq, w := 1, aw := w, a := bk, b := xa }
            b.node { op := .not, w := 1, a := eq })
      | .lshr | .ashr =>
        if f.exact then
          let (b, ls) := b.node { op := .lshr, w, a := xa, b := ya }
          let (b, bk) := b.node { op := .shl, w, a := ls, b := ya }
          let (b, eq) := b.node { op := .eq, w := 1, aw := w, a := bk, b := xa }
          some (b.node { op := .not, w := 1, a := eq })
        else none
      | _ => none
    match ov? with
    | none => .ok b (.int w r)
    | some (b, ov) =>
      if b.bit ov then .ok (b.assume ov) (.conc (.poison (.int w)))
      else
        let (b, nov) := b.node { op := .not, w := 1, a := ov }
        .ok (b.assume nov) (.int w r)
  | .udiv | .urem | .sdiv | .srem =>
    let (b, z) := b.node { op := .eq, w := 1, aw := w, a := ya, b := .imm 0 }
    let (b, c) := match op with
      | .sdiv | .srem =>
        let (b, x1) := b.node { op := .eq, w := 1, aw := w, a := xa, b := intMinArg w }
        let (b, y1) := b.node { op := .eq, w := 1, aw := w, a := ya, b := onesArg w }
        let (b, ov) := b.node { op := .and, w := 1, a := x1, b := y1 }
        b.node { op := .or, w := 1, a := z, b := ov }
      | _ => (b, z)
    if b.bit c then
      if tgt.kind == .div && tgt.line == line then .hit b c else .stop "division fault"
    else
    let (b, nc) := b.node { op := .not, w := 1, a := c }
    let b := b.assume nc
    let ex? : Option (B × Arg) := match op with
      | .udiv => if f.exact then
          let (b, rem) := b.node { op := .urem, w, a := xa, b := ya }
          let (b, rz) := b.node { op := .eq, w := 1, aw := w, a := rem, b := .imm 0 }
          some (b.node { op := .not, w := 1, a := rz })
        else none
      | .sdiv => if f.exact then
          let (b, rem) := b.node { op := .srem, w, a := xa, b := ya }
          let (b, rz) := b.node { op := .eq, w := 1, aw := w, a := rem, b := .imm 0 }
          some (b.node { op := .not, w := 1, a := rz })
        else none
      | _ => none
    match ex? with
    | some (b, ov) =>
      if b.bit ov then .ok (b.assume ov) (.conc (.poison (.int w)))
      else
        let (b, nov) := b.node { op := .not, w := 1, a := ov }
        let (b, r) := (b.assume nov).node
          { op := match op with | .udiv => .udiv | .urem => .urem | .sdiv => .sdiv | _ => .srem,
            w, a := xa, b := ya }
        .ok b (.int w r)
    | none =>
      let (b, r) := b.node
        { op := match op with | .udiv => .udiv | .urem => .urem | .sdiv => .sdiv | _ => .srem,
          w, a := xa, b := ya }
      .ok b (.int w r)
  | _ => .stop "float operation on integers"

/-- The width of an instruction on `x` and `y` with an unknown operand. -/
def SV.width2 (x y : SV) : Option Nat := x.width.orElse fun _ => y.width

/-- Scalar lane of an integer binary instruction (handles concrete, symbolic and poison). -/
def sibinLane (line : Nat) (b : B) (op : BinOp) (fl : Flags) (lane : Ty) (x y : SV) : LaneOut :=
  if x.unset || y.unset then .fault b (.unsupported "use of a local before its definition")
  else if x.hasUndef || y.hasUndef then .stop "undef operand"
  else match x, y with
  | _, .conc (.poison _) =>
    if Eval.isDiv op then .fault b (.poisonUse "divisor") else .ok b (.conc (.poison lane))
  | .conc (.poison _), .conc (.int _ 0) | .conc (.poison _), .conc (.wide _ 0 0) =>
    if Eval.isDiv op then .fault b .divByZero else .ok b (.conc (.poison lane))
  | .conc (.poison _), .int _ _ =>
    if Eval.isDiv op then .stop "symbolic divisor with poison dividend" else .ok b (.conc (.poison lane))
  | .conc (.poison _), _ => .ok b (.conc (.poison lane))
  | _, _ =>
    match SV.width2 x y with
    | none => .stop "operands"
    | some w =>
      if !(0 < w ∧ w ≤ 64) then .stop "width" else
      match intArg w x, intArg w y with
      | some xa, some ya => sibinWLane tgt line b op fl w xa ya
      | _, _ => .stop "operands"

/-- An integer instruction with an unknown or vector operand. -/
def sibin (ins : PI) (s : SThread) (m : σ) (b : B) (op : BinOp) (fl : Flags) (lane : Ty)
    (x y : SV) : SOut σ :=
  if x.unset || y.unset then sfault E tgt ins b (.unsupported "use of a local before its definition")
  else if x.hasUndef || y.hasUndef then .stop "undef operand"
  else match x.asVec, y.asVec with
  | some xs, some ys => finishLane E tgt ins s m (sVecBin (sibinLane tgt ins.line · op fl lane) b xs ys)
  | none, none => finishLane E tgt ins s m (sibinLane tgt ins.line b op fl lane x y)
  | _, _ => .stop "vector and scalar operands"

/-- A comparison on `w`-bit formula operands. -/
def sicmpWLane (b : B) (pr : ICmp) (w : Nat) (xa ya : Arg) : LaneOut :=
  let cmp (o : Symb.Op) (u v : Arg) : B × Arg := b.node { op := o, w := 1, aw := w, a := u, b := v }
  let br := match pr with
    | .eq => cmp .eq xa ya
    | .ne => (cmp .eq xa ya).1.node { op := .not, w := 1, a := (cmp .eq xa ya).2 }
    | .ult => cmp .ult xa ya
    | .ugt => cmp .ult ya xa
    | .ule => cmp .ule xa ya
    | .uge => cmp .ule ya xa
    | .slt => cmp .slt xa ya
    | .sgt => cmp .slt ya xa
    | .sle => cmp .sle xa ya
    | .sge => cmp .sle ya xa
  .ok br.1 (.int 1 br.2)

/-- Scalar lane of an integer comparison (handles concrete, symbolic and poison). -/
def sicmpLane (b : B) (pr : ICmp) (x y : SV) : LaneOut :=
  if x.unset || y.unset then .fault b (.unsupported "use of a local before its definition")
  else if x.hasUndef || y.hasUndef then .stop "undef operand"
  else match x, y with
  | .conc (.poison _), _ | _, .conc (.poison _) => .ok b (.conc (.poison (.int 1)))
  | _, _ =>
    match SV.width2 x y with
    | none => .stop "operands"
    | some w =>
      if !(0 < w ∧ w ≤ 64) then .stop "width" else
      match intArg w x, intArg w y with
      | some xa, some ya => sicmpWLane b pr w xa ya
      | _, _ => .stop "operands"

/-- A comparison with an unknown or vector operand. -/
def sicmp (ins : PI) (s : SThread) (m : σ) (b : B) (pr : ICmp) (x y : SV) : SOut σ :=
  if x.unset || y.unset then sfault E tgt ins b (.unsupported "use of a local before its definition")
  else if x.hasUndef || y.hasUndef then .stop "undef operand"
  else match x.asVec, y.asVec with
  | some xs, some ys => finishLane E tgt ins s m (sVecBin (sicmpLane · pr) b xs ys)
  | none, none => finishLane E tgt ins s m (sicmpLane b pr x y)
  | _, _ => .stop "vector and scalar operands"

/-- Scalar lane of a cast (integer casts, float casts, pointer casts, poison). -/
def scastLane (b : B) (op : CastOp) (s d : Ty) (x : SV) : LaneOut :=
  if x.unset then .fault b (.unsupported "use of a local before its definition")
  else if x.hasUndef then .stop "undef operand"
  else match x with
  | .conc (.poison _) => .ok b (.conc (.poison d))
  | _ =>
    match op, s, d, x with
    | .zext, .int w, .int v, _ =>
      if !(0 < w ∧ w < v ∧ v ≤ 64) then .stop "zext widths" else
      match intArg w x with
      | some xa =>
        let (b, r) := b.node { op := .zext, w := v, aw := w, a := xa }
        .ok b (.int v r)
      | none => .stop "zext operand"
    | .sext, .int w, .int v, _ =>
      if !(0 < w ∧ w < v ∧ v ≤ 64) then .stop "sext widths" else
      match intArg w x with
      | some xa =>
        let (b, r) := b.node { op := .sext, w := v, aw := w, a := xa }
        .ok b (.int v r)
      | none => .stop "sext operand"
    | .trunc, .int w, .int v, _ =>
      if !(0 < v ∧ v < w ∧ w ≤ 64) then .stop "trunc widths" else
      match intArg w x with
      | some xa =>
        let (b, r) := b.node { op := .extract 0, w := v, aw := w, a := xa }
        .ok b (.int v r)
      | none => .stop "trunc operand"
    | .fpext, .float k, .float ko, _ | .fptrunc, .float k, .float ko, _ =>
      if x.isFlt k then .ok b (.flt ko) else .stop "float cast operand"
    | .sitofp, .int w, .float ko, _ | .uitofp, .int w, .float ko, _ =>
      if 0 < w ∧ w ≤ 64 ∧ (intArg w x).isSome then .ok b (.flt ko) else .stop "itof cast operand"
    | .addrspacecast, _, .ptr _ as, .ptr as0 alloc baseOff off =>
      .ok b (.ptr (if alloc == 0 then as else as0) alloc baseOff off)
    | .addrspacecast, _, .ptr _ as, .conc (.ptr as0 p) =>
      .ok b (.conc (.ptr (if p.alloc == 0 then as else as0) p))
    | _, _, _, _ => .stop "cast of an unknown value"

/-- A cast of an unknown or vector operand. -/
def scast (ins : PI) (s : SThread) (m : σ) (b : B) (op : CastOp) (src dst : Ty) (pz : Val) (x : SV) :
    SOut σ :=
  if x.unset then sfault E tgt ins b (.unsupported "use of a local before its definition")
  else if x.hasUndef then .stop "undef operand"
  else match op with
  | .bitcast =>
    if isPtrTy src && isPtrTy dst then sput ins s m b x 0
    else match x with
      | .conc (.poison _) => sput ins s m b (.conc pz) 0
      | _ => .stop "bitcast of an unknown value"
  | _ =>
    let sl := laneOf src
    let dl := laneOf dst
    match x.asVec with
    | some xs => finishLane E tgt ins s m (sVecUn (scastLane · op sl dl) b xs)
    | none => finishLane E tgt ins s m (scastLane b op sl dl x)

/-- Scalar `select` lane. -/
def sselectLane (b : B) (c x y : SV) (pz : Val) : LaneOut :=
  match c with
  | .conc (.int _ cb) => .ok b (if cb &&& 1 != 0 then x else y)
  | .conc (.poison _) => .ok b (.conc pz)
  | .int 1 ca =>
    let w := (SV.width2 x y).getD 0
    match intArg w x, intArg w y with
    | some xa, some ya =>
      if 0 < w ∧ w ≤ 64 then
        let (b, r) := b.node { op := .ite, w, a := xa, b := ya, c := ca }
        .ok b (.int w r)
      else .stop "select widths"
    | _, _ =>
      if b.bit ca then .ok (b.assume ca) x
      else
        let (b, nc) := b.node { op := .not, w := 1, a := ca }
        .ok (b.assume nc) y
  | _ => .stop "select condition"

/-- `select` with an unknown or vector operand. -/
def sselect (ins : PI) (s : SThread) (m : σ) (b : B) (c x y : SV) (pz : Val) : SOut σ :=
  if c.unset then sfault E tgt ins b (.unsupported "use of a local before its definition")
  else if c.hasUndef then .stop "undef operand"
  else match c.asVec with
  | some cs =>
    match x.asVec, y.asVec, pz with
    | some xs, some ys, .vec pzs =>
      if cs.size == xs.size && xs.size == ys.size && ys.size == pzs.size then
        let rec go (i : Nat) (b : B) (acc : Array SV) : LaneOut :=
          if h1 : i < cs.size then
            if h2 : i < xs.size then
              if h3 : i < ys.size then
                if h4 : i < pzs.size then
                  match sselectLane b cs[i] xs[i] ys[i] pzs[i] with
                  | .ok b' v => go (i + 1) b' (acc.push v)
                  | .fault b' flt => .fault b' flt
                  | .hit b' c => .hit b' c
                  | .stop why => .stop why
                else .stop "vector select"
              else .stop "vector select"
            else .stop "vector select"
          else .ok b (.vec acc)
        finishLane E tgt ins s m (go 0 b #[])
      else .stop "vector select length"
    | _, _, _ => .stop "vector select of non-vectors"
  | none => finishLane E tgt ins s m (sselectLane b c x y pz)

def isFltOp : BinOp → Bool
  | .fadd | .fsub | .fmul | .fdiv | .frem => true
  | _ => false

def sfbinLane (b : B) (op : BinOp) (k : FKind) (x y : SV) : LaneOut :=
  if !isFltOp op then .stop "not a float op"
  else match x, y with
  | .conc (.poison _), _ | _, .conc (.poison _) => .ok b (.conc (.poison (.float k)))
  | _, _ => if x.isFlt k && y.isFlt k then .ok b (.flt k) else .stop "float operation on unknown values"

def sfnegLane (b : B) (k : FKind) (x : SV) : LaneOut :=
  match x with
  | .conc (.poison _) => .ok b (.conc (.poison (.float k)))
  | _ => if x.isFlt k then .ok b (.flt k) else .stop "fneg"

/-! ## Symbolic GEP, vectors and aggregates -/

/-- Sign-extend a scalar integer GEP index to a 64-bit formula operand. -/
def sgepIdx64 (b : B) : SV → Option (B × Arg)
  | .int w a =>
    if 0 < w ∧ w ≤ 64 then
      if w == 64 then some (b, a) else some (b.node { op := .sext, w := 64, aw := w, a })
    else none
  | .conc (.int w x) =>
    if 0 < w ∧ w ≤ 64 then some (b, .imm (BitVec.ofInt 64 (sextIdx w x)).toNat) else none
  | _ => none

def sgepScale (b : B) (iv : Arg) (stride : Nat) : B × Arg :=
  b.node { op := .mul, w := 64, a := iv, b := .imm (stride % 2 ^ 64) }

def sgepRest (L : Layout) : Nat → B → Ty → List SV → Arg → Option (B × Arg)
  | _, b, _, [], acc => some (b, acc)
  | 0, _, _, _, _ => none
  | fuel + 1, b, t, sv :: rest, acc =>
    match L.resolve t with
    | .struct fs packed =>
      match sv with
      | .conc (.int w x) =>
        if 0 < w ∧ w ≤ 64 then
          let k := (x &&& mask w).toNat
          match fs[k]?, L.fieldOffsets fs packed with
          | some f, .ok offs =>
            let o := offs.getD k 0
            let (b, acc') := b.node { op := .add, w := 64, a := acc, b := .imm (o % 2 ^ 64) }
            sgepRest L fuel b f rest acc'
          | _, _ => none
        else none
      | _ => none
    | .arr _ e =>
      match L.info e, sgepIdx64 b sv with
      | .ok ie, some (b, iv) =>
        let (b, term) := sgepScale b iv ie.alloc
        let (b, acc') := b.node { op := .add, w := 64, a := acc, b := term }
        sgepRest L fuel b e rest acc'
      | _, _ => none
    | .vec _ e =>
      if (match L.resolve e with | .int 1 => true | _ => false) then none else
      match L.info e, sgepIdx64 b sv with
      | .ok ie, some (b, iv) =>
        let (b, term) := sgepScale b iv ie.size
        let (b, acc') := b.node { op := .add, w := 64, a := acc, b := term }
        sgepRest L fuel b e rest acc'
      | _, _ => none
    | _ => none

/-- Compute the 64-bit signed byte delta of a GEP with symbolic/concrete scalar indices. -/
def sgepDelta (L : Layout) (b : B) (srcTy : Ty) : List SV → Option (B × Arg)
  | [] => some (b, .imm 0)
  | sv :: rest =>
    match L.info srcTy, sgepIdx64 b sv with
    | .ok i0, some (b, iv) =>
      let (b, t0) := sgepScale b iv i0.alloc
      sgepRest L layoutFuel b srcTy rest t0
    | _, _ => none

def sgep (ins : PI) (s : SThread) (m : σ) (b : B) (srcTy : Ty) (base : SV) (idx : Array SV)
    (pz : Val) : SOut σ :=
  if base.unset || idx.any (·.unset) then
    sfault E tgt ins b (.unsupported "use of a local before its definition")
  else if base.hasUndef || idx.any (·.hasUndef) then .stop "undef operand"
  else if base.isPoison || idx.any (·.isPoison) then sput ins s m b (.conc pz) 0
  else
    match sgepDelta E.layout b srcTy idx.toList with
    | none => .stop "gep indices"
    | some (b, d) =>
      match base with
      | .conc (.ptr as p) => sput ins s m b (.ptr as p.alloc p.off d) 0
      | .ptr as alloc baseOff off1 =>
        let (b, ov) := b.saddOvf 64 off1 d
        if b.bit ov then .stop "chained GEP offset overflow"
        else
          let (b, nov) := b.node { op := .not, w := 1, a := ov }
          let (b, off') := (b.assume nov).node { op := .add, w := 64, a := off1, b := d }
          sput ins s m b (.ptr as alloc baseOff off') 0
      | _ => .stop "gep base"

def sShuffleFill (as bs : Array SV) (mask : Array (Option Nat)) (ud : SV) (keep : Nat) (i : Nat)
    (out : Array SV) : Option (Array SV) :=
  if h : i < mask.size then
    match mask[i] with
    | some k =>
      if k < as.size then
        if keep == 2 && k == i then sShuffleFill as bs mask ud keep (i + 1) out
        else sShuffleFill as bs mask ud keep (i + 1) (out.set! i as[k]!)
      else if k < as.size + bs.size then
        if keep == 1 && k == as.size + i then sShuffleFill as bs mask ud keep (i + 1) out
        else sShuffleFill as bs mask ud keep (i + 1) (out.set! i bs[k - as.size]!)
      else none
    | none => sShuffleFill as bs mask ud keep (i + 1) (if keep != 0 then out.set! i ud else out)
  else some out
termination_by mask.size - i

def sShuffleValGen (as bs : Array SV) (mask : Array (Option Nat)) (ud : SV) : Option SV :=
  let n := as.size
  let sz := mask.size
  let last := mask[sz - 1]?.getD none
  let keep : Nat := if sz > 0 && sz == bs.size && last == some (n + sz - 1) then 1
    else if sz > 0 && sz == n && last == some (sz - 1) then 2 else 0
  let out : Array SV := if keep == 1 then bs else if keep == 2 then as
    else Array.replicate sz ud
  (sShuffleFill as bs mask ud keep 0 out).map .vec

def sShuffleVal (as bs : Array SV) (sh : Shuf) (ud : SV) : Option SV :=
  if sh.inRange && as.size == sh.n1 && bs.size == sh.n2 then
    let base := if sh.keep == 1 then bs else if sh.keep == 2 then as
      else Array.replicate sh.mask.size ud
    some (.vec (sh.sets.foldl (fun out (i, m) => out.set! i (match m with
      | some k => if k < sh.n1 then as[k]! else bs[k - sh.n1]!
      | none => ud)) base))
  else sShuffleValGen as bs sh.mask ud

def sExtractVal : SV → List Nat → R SV
  | v, [] => pure v
  | v, i :: is =>
    match v.asAgg with
    | some es => if h : i < es.size then sExtractVal es[i] is
        else throw (.unsupported "extractvalue index out of range")
    | none => throw (.unsupported "extractvalue of a non-aggregate")

def sInsertVal : SV → List Nat → SV → R SV
  | _, [], e => pure e
  | v, i :: is, e =>
    match v.asAgg with
    | some es => if h : i < es.size then do
          let x ← sInsertVal es[i] is e
          pure (.agg (es.set i x))
        else throw (.unsupported "insertvalue index out of range")
    | none => throw (.unsupported "insertvalue of a non-aggregate")

/-- A value instruction with an unknown, vector, aggregate or symbolic-pointer operand. -/
def ssym (ins : PI) (s : SThread) (m : σ) (b : B) : SOut σ :=
  let f := sfetch s.regs
  match ins.op with
  | .ibin op fl lane a c => sibin E tgt ins s m b op fl lane (f a) (f c)
  | .icmp pr _ a c => sicmp E tgt ins s m b pr (f a) (f c)
  | .cast op _ src dst a pz => scast E tgt ins s m b op src dst pz (f a)
  | .select c a d pz => sselect E tgt ins s m b (f c) (f a) (f d) pz
  | .gep srcTy _ base idx pz => sgep E tgt ins s m b srcTy (f base) (idx.map f) pz
  | .freeze a =>
    let x := f a
    if x.unset then sfault E tgt ins b (.unsupported "use of a local before its definition")
    else if x.hasUndef || x.poisoned then .stop "freeze"
    else sput ins s m b x 0
  | .fbin op _ k a c =>
    let x := f a
    let y := f c
    if x.unset || y.unset then sfault E tgt ins b (.unsupported "use of a local before its definition")
    else if x.hasUndef || y.hasUndef then .stop "undef operand"
    else match x.asVec, y.asVec with
    | some xs, some ys => finishLane E tgt ins s m (sVecBin (sfbinLane · op k) b xs ys)
    | none, none => finishLane E tgt ins s m (sfbinLane b op k x y)
    | _, _ => .stop "float operation on unknown values"
  | .fneg _ k a =>
    let x := f a
    if x.unset then sfault E tgt ins b (.unsupported "use of a local before its definition")
    else if x.hasUndef then .stop "undef operand"
    else match x.asVec with
    | some xs => finishLane E tgt ins s m (sVecUn (sfnegLane · k) b xs)
    | none => finishLane E tgt ins s m (sfnegLane b k x)
  | .extractelement v i pz =>
    match (f v).asVec, f i with
    | some _, .conc (.poison _) => sput ins s m b (.conc pz) 0
    | some es, .conc iv =>
      if Eval.hasUndef iv then .stop "undef operand" else
      match indexOf iv with
      | some k => sput ins s m b (es.getD k (.conc pz)) 0
      | none => sfault E tgt ins b (.unsupported "extractelement index")
    | some es, .int w ia =>
      if !(0 < w ∧ w ≤ 64) then .stop "extractelement index width" else
      let k := (b.val w ia).toNat
      let (b, eq) := b.node { op := .eq, w := 1, aw := w, a := ia, b := .imm k }
      sput ins s m (b.assume eq) (es.getD k (.conc pz)) 0
    | _, _ => .stop "extractelement"
  | .insertelement v e i pz =>
    if (f v).unset || (f e).unset || (f i).unset then
      sfault E tgt ins b (.unsupported "use of a local before its definition")
    else match (f v).asVec, f i with
    | some _, .conc (.poison _) => sput ins s m b (.conc pz) 0
    | some es, .conc iv =>
      if Eval.hasUndef iv then .stop "undef operand" else
      match indexOf iv with
      | some k => sput ins s m b (if k < es.size then .vec (es.set! k (f e)) else .conc pz) 0
      | none => sfault E tgt ins b (.unsupported "insertelement index")
    | some es, .int w ia =>
      if !(0 < w ∧ w ≤ 64) then .stop "insertelement index width" else
      let k := (b.val w ia).toNat
      let (b, eq) := b.node { op := .eq, w := 1, aw := w, a := ia, b := .imm k }
      sput ins s m (b.assume eq) (if k < es.size then .vec (es.set! k (f e)) else .conc pz) 0
    | _, _ => .stop "insertelement"
  | .shufflevector a c sh ud =>
    match (f a).asVec, (f c).asVec with
    | some as, some bs =>
      match sShuffleVal as bs sh (.conc ud) with
      | some v => sput ins s m b v 0
      | none => sfault E tgt ins b (.unsupported "shufflevector mask out of range")
    | _, _ => .stop "shufflevector"
  | .extractvalue a idx =>
    match sExtractVal (f a) idx with
    | .ok v => sput ins s m b v 0
    | .error e => sfault E tgt ins b e
  | .insertvalue a e idx =>
    if (f a).unset || (f e).unset then
      sfault E tgt ins b (.unsupported "use of a local before its definition")
    else match sInsertVal (f a) idx (f e) with
    | .ok v => sput ins s m b v 0
    | .error e => sfault E tgt ins b e
  | _ => .stop "unknown operand"

/-- A conditional branch on `c`. -/
def scondbr (ins : PI) (s : SThread) (m : σ) (b : B) (c : SV) (te fe : Edge) : SOut σ :=
  match c with
  | .conc (.int _ cb) => sjump ins s m b (if cb &&& 1 != 0 then te else fe)
  | .int 1 ca =>
    if b.bit ca then sjump ins s m (b.assume ca) te
    else
      let (b, nc) := b.node { op := .not, w := 1, a := ca }
      sjump ins s m (b.assume nc) fe
  | .conc x => sfault E tgt ins b (if isUnset x then .unsupported "use of a local before its definition"
      else .poisonUse "branch condition")
  | _ => .stop "branch condition"

/-- Assume that the `w`-bit operand `a` is not `v`. -/
def B.assumeNe (b : B) (w : Nat) (a : Arg) (v : Nat) : B :=
  let e := b.node { op := .eq, w := 1, aw := w, a, b := .imm v }
  let ne := e.1.node { op := .not, w := 1, a := e.2 }
  ne.1.assume ne.2

def sswitch (ins : PI) (s : SThread) (m : σ) (b : B) (c : SV) (dflt : Edge)
    (cases : Array (UInt64 × Edge)) : SOut σ :=
  match c with
  | .conc (.int _ cb) => sjump ins s m b ((cases.find? (·.1 == cb)).elim dflt (·.2))
  | .conc (.wide _ lo hi) => sjump ins s m b (if hi == 0 then (cases.find? (·.1 == lo)).elim dflt (·.2) else dflt)
  | .int w ca =>
    if !(0 < w ∧ w ≤ 64 ∧ cases.all (·.1.toNat < 2 ^ w)) then .stop "switch widths" else
    let g := u64 (b.val w ca)
    match cases.find? (·.1 == g) with
    | some (v, e) =>
      let (b, q) := b.node { op := .eq, w := 1, aw := w, a := ca, b := .imm v.toNat }
      sjump ins s m (b.assume q) e
    | none => sjump ins s m (cases.foldl (fun b ce => b.assumeNe w ca ce.1.toNat) b) dflt
  | .conc x => sfault E tgt ins b (if isUnset x then .unsupported "use of a local before its definition"
      else .poisonUse "switch condition")
  | _ => .stop "switch condition"

/-- Is `t` a scalar leaf type (whose `Layout.decode` reads exactly `leafSize t` bytes)? -/
def isScalarLeaf : Ty → Bool
  | .int w => w ≤ 64
  | .float _ | .ptr .. => true
  | _ => false

/-- Exact type match for scalar symbolic private slots (`.int` and `.float`). -/
def slotTyEq : Ty → Ty → Bool
  | .int w1, .int w2 => w1 == w2
  | .float k1, .float k2 => k1 == k2
  | _, _ => false

/-- Private-memory load at a concrete pointer `ptr = .ptr as q` with symbolic overlay `s.sm`. -/
def sloadPriv (ins : PI) (s : SThread) (m : σ) (b : B) (ty : Ty) (as : AddrSpace) (q : Ptr)
    (al : Option Nat) : SOut σ :=
  let ptr := Val.ptr as q
  match s.sm.find? (fun sl => sl.alloc == q.alloc && sl.off == q.off && slotTyEq sl.ty ty && sl.val.isSome) with
  | some sl =>
    match sl.val with
    | some sv =>
      if (ops.load m ty ptr al).isOk then sput ins s m b sv 0
      else match ops.load m ty ptr al with
        | .error f => sfault E tgt ins b f
        | .ok _ => .stop "unreachable"
    | none => .stop "partial overlap with symbolic private slot"
  | none =>
    if s.sm.all (·.alloc != q.alloc) then
      match ops.load m ty ptr al with
      | .ok v => sput ins s m b (.conc v) 0
      | .error f => sfault E tgt ins b f
    else if isScalarLeaf ty && s.sm.all (!SSlot.overlaps q.alloc q.off (leafSize ty) ·) then
      match ops.load m ty ptr al with
      | .ok v => sput ins s m b (.conc v) 0
      | .error f => sfault E tgt ins b f
    else .stop "partial overlap with symbolic private slot"

/-- A load of shared or private memory (concrete or symbolic pointer). -/
def sload (ins : PI) (s : SThread) (m : σ) (b : B) (ty : Ty) (a : Opnd) (al : Option Nat) :
    SOut σ :=
  match sfetch s.regs a with
  | .conc av => match address av with
    | .ok ptr =>
      if p.shared ptr then
        if tgt.hit E (.load ty ptr al ins.line) then .hit b (.imm 1) else
        match ptr with
        | .ptr _ q =>
          if (E.size q.alloc).isNone then .stop "load of memory outside the launch" else
          match E.read ty q with
          | some v => sresume s m b ins (some (.conc v))
          | none => match sanswer E.layout ty b with
            | some (b, x) => sresume s m b ins (some x)
            | none => .stop "load of an unknown value of this type"
        | _ => .stop "address"
      else match ptr with
        | .ptr as q => sloadPriv ops E tgt ins s m b ty as q al
        | _ => .stop "address"
    | .error f => sfault E tgt ins b f
  | .ptr as alloc baseOff off =>
    if p.shared (.ptr as ⟨alloc, 0⟩) then
      match E.size alloc with
      | none => .stop "load of memory outside the launch"
      | some n =>
        match b.oob66 baseOff off n (E.bytes ty) with
        | none => .stop "symbolic load offset out of range"
        | some (b, oob) =>
          if b.bit oob then
            if tgt.kind == .read && tgt.line == ins.line then .hit b oob
            else match sanswer E.layout ty (b.assume oob) with
              | some (b, x) => sresume s m b ins (some x)
              | none => .stop "load of an unknown value of this type"
          else
            if E.fixed alloc then .stop "symbolic load of known memory"
            else
              let (b, inb) := b.node { op := .not, w := 1, a := oob }
              match sanswer E.layout ty (b.assume inb) with
              | some (b, x) => sresume s m b ins (some x)
              | none => .stop "load of an unknown value of this type"
    else
      let g := b.val 64 off
      let (b, eq) := b.node { op := .eq, w := 1, aw := 64, a := off, b := .imm g.toNat }
      sloadPriv ops E tgt ins s m (b.assume eq) ty as ⟨alloc, baseOff + g.toInt⟩ al
  | _ => .stop "unknown address"

/-- Private-memory store at a concrete pointer `.ptr as q` with symbolic overlay `s.sm`. -/
def sstorePriv (ins : PI) (s : SThread) (m : σ) (b : B) (ty : Ty) (x : SV) (as : AddrSpace)
    (q : Ptr) (al : Option Nat) : SOut σ :=
  let ptr := Val.ptr as q
  match x with
  | .conc xv =>
    match E.layout.info ty with
    | .ok info =>
      match ops.store m ty xv ptr al with
      | .ok m' =>
        let sm' := updateSlots q.alloc q.off info.size s.sm
        snext ins { s with
          pc := s.pc + 1, steps := s.steps + 1, notes := s.notes ||| 0, sm := sm' } m' b
      | .error f => sfault E tgt ins b f
    | .error _ =>
      if s.sm.isEmpty then
        match ops.store m ty xv ptr al with
        | .ok m' => snext ins { s with
            pc := s.pc + 1, steps := s.steps + 1, notes := s.notes ||| 0 } m' b
        | .error f => sfault E tgt ins b f
      else .stop "layout of private store"
  | .int w a =>
    match ty with
    | .int w' =>
      if !(w' = w ∧ 0 < w ∧ w ≤ 64) then .stop "private int store width" else
      match ops.store m (.int w) (.int w 0) ptr al with
      | .ok m' =>
        let sz := (w + 7) / 8
        let sm' := ⟨q.alloc, q.off, sz, .int w, some (.int w a)⟩ ::
          updateSlots q.alloc q.off sz s.sm
        snext ins { s with
          pc := s.pc + 1, steps := s.steps + 1, notes := s.notes ||| 0, sm := sm' } m' b
      | .error f => sfault E tgt ins b f
    | _ => .stop "private int store type mismatch"
  | .flt k =>
    match ty with
    | .float k' =>
      if k' != k then .stop "private float store kind mismatch" else
      match ops.store m (.float k) (.flt k 0) ptr al with
      | .ok m' =>
        let sz := k.bits / 8
        let sm' := ⟨q.alloc, q.off, sz, .float k, some (.flt k)⟩ ::
          updateSlots q.alloc q.off sz s.sm
        snext ins { s with
          pc := s.pc + 1, steps := s.steps + 1, notes := s.notes ||| 0, sm := sm' } m' b
      | .error f => sfault E tgt ins b f
    | _ => .stop "private float store type mismatch"
  | _ => .stop "unknown value stored to private memory"

def sstore (ins : PI) (s : SThread) (m : σ) (b : B) (ty : Ty) (v a : Opnd) (al : Option Nat) :
    SOut σ :=
  let x := sfetch s.regs v
  if x.unset then sfault E tgt ins b (.unsupported "use of a local before its definition") else
  match sfetch s.regs a with
  | .conc av => match address av with
    | .ok ptr =>
      if p.shared ptr then
        if tgt.hit E (.store ty x.val ptr al ins.line) then .hit b (.imm 1) else
        match ptr with
        | .ptr _ q =>
          if E.inb ty q && !E.fixed q.alloc && !x.poisoned then sresume s m b ins none
          else .stop "store out of bounds or to known memory elsewhere"
        | _ => .stop "address"
      else match ptr with
        | .ptr as q => sstorePriv ops E tgt ins s m b ty x as q al
        | _ => .stop "address"
    | .error f => sfault E tgt ins b f
  | .ptr as alloc baseOff off =>
    if p.shared (.ptr as ⟨alloc, 0⟩) then
      match E.size alloc with
      | none => .stop "store to memory outside the launch"
      | some n =>
        match b.oob66 baseOff off n (E.bytes ty) with
        | none => .stop "symbolic store offset out of range"
        | some (b, oob) =>
          if b.bit oob then
            if tgt.kind == .write && tgt.line == ins.line then .hit b oob
            else .stop "store out of bounds elsewhere"
          else
            if !E.fixed alloc && !x.poisoned then
              let (b, inb) := b.node { op := .not, w := 1, a := oob }
              sresume s m (b.assume inb) ins none
            else .stop "store to known memory or poisoned value"
    else
      let g := b.val 64 off
      let (b, eq) := b.node { op := .eq, w := 1, aw := 64, a := off, b := .imm g.toNat }
      sstorePriv ops E tgt ins s m (b.assume eq) ty x as ⟨alloc, baseOff + g.toInt⟩ al
  | _ => .stop "unknown address"

/-- `Eval.step`'s count of an `alloca` with count operand `x`. -/
def countOf (x : Val) : R Nat :=
  match x with
  | .int _ b => pure b.toNat
  | x => if isUnset x then throw (.unsupported "use of a local before its definition")
    else throw (.poisonUse "alloca count")

/-- A barrier, fence or SIMD collective with operands `vs`. -/
def ssync (ins : PI) (s : SThread) (m : σ) (b : B) (k : Sync) (rty : Ty) (vs : Array SV) : SOut σ :=
  if vs.any (·.unset) then sfault E tgt ins b (.unsupported "use of a local before its definition") else
  match k with
  | .barrier _ | .fence => sresume s m b ins none
  | .simd .. => match sanswer E.layout rty b with
    | some (b, x) => sresume s m b ins (some x)
    | none => .stop "collective of this type"
  | .atomic _ => .stop "atomic"

def scount (regs : Array SV) : Option Opnd → R Nat
  | none => pure 1
  | some c => match sfetch regs c with
    | .conc x => countOf x
    | _ => throw (.unsupported "unknown alloca count")

/-- Drop symbolic private-memory slots belonging to a freed allocation. -/
def dropAllocSlots (sm : List SSlot) : Val → List SSlot
  | .ptr _ q => sm.filter (·.alloc != q.alloc)
  | _ => sm

/-- External intrinsics that never read or modify private memory. -/
def isNoopExt (name : String) : Bool :=
  match name.splitOn "." with
  | "llvm" :: b :: _ => b == "assume" || b == "dbg"
  | _ => false

/-- Is `name` an `llvm.lifetime.{start,end}.*` intrinsic? -/
def lifetimeDir (name : String) : Option Bool :=
  match name.splitOn "." with
  | "llvm" :: "lifetime" :: dir :: _ => some (dir == "start")
  | _ => none

/-- Call of a defined function in the module. -/
def scall (ins : PI) (s : SThread) (m : σ) (b : B) (g : Nat) (args : Array Opnd) : SOut σ :=
  if s.depth ≥ p.maxDepth then sfault E tgt ins b (.unsupported s!"call depth above {p.maxDepth}")
  else
    let callee := p.fns.getD g default
    let init := Array.replicate callee.nregs (.conc unset)
    let fregs := (List.range args.size).foldl
      (fun r i => r.setIfInBounds (i + 1) (sfetch s.regs args[i]!)) init
    snext ins { s with
      fn := g, pc := 0, regs := fregs, allocs := [], dst := ins.dst,
      stack := ⟨s.fn, s.pc + 1, s.regs, s.allocs, s.dst⟩ :: s.stack,
      depth := s.depth + 1, steps := s.steps + 1 } m b

/-- Return from a defined function (or stop if returning from the kernel). -/
def sret (ins : PI) (s : SThread) (m : σ) (b : B) (v : Option Opnd) : SOut σ :=
  let rv := v.map (sfetch s.regs)
  if rv.any (·.unset) then sfault E tgt ins b (.unsupported "use of a local before its definition")
  else
    let m' := s.allocs.foldl ops.free m
    match s.stack with
    | [] => .stop "the thread returns before the fault"
    | ⟨cf, cpc, cregs, calloc, cdst⟩ :: rest =>
      let cregs := match rv with
        | some x => cregs.setIfInBounds s.dst x
        | none => cregs
      snext ins { s with
        fn := cf, pc := cpc, regs := cregs, allocs := calloc, dst := cdst,
        stack := rest, depth := s.depth - 1, steps := s.steps + 1 } m' b

/-- Execute the instruction at `s`'s pc. -/
def sstep (s : SThread) (m : σ) (b : B) : SOut σ :=
  let ins := insAt p s.fn s.pc
  let f := sfetch s.regs
  match pureOpnds ins.op with
  | some os =>
    if os.all (fun o => (f o).isConc) then
      match pv ops (fun o => (f o).val) ins.op with
      | .put (.ok v) n => sput ins s m b (.conc v) n
      | .put (.error e) _ => sfault E tgt ins b e
      | .fault e => sfault E tgt ins b e
    else ssym E tgt ins s m b
  | none => match ins.op with
    | .load ty a al => sload ops p E tgt ins s m b ty a al
    | .store ty v a al => sstore ops p E tgt ins s m b ty v a al
    | .alloca ty cnt al =>
      match scount s.regs cnt with
      | .error e => sfault E tgt ins b e
      | .ok n => match ops.alloca m ty n al with
        | .ok (m', ptr) =>
          snext ins { s with
            pc := s.pc + 1, regs := s.regs.setIfInBounds ins.dst (.conc ptr),
            allocs := ptr :: s.allocs, steps := s.steps + 1 } m' b
        | .error e => sfault E tgt ins b e
    | .call g args => scall p E tgt ins s m b g args
    | .ext name rty args =>
      if name == "airlean.function_table_entry_not_set" || name == "airlean.indirect_call" then
        .stop "indirect call" else
      let vs := args.map f
      if !vs.all (·.isConc) then .stop "call with unknown arguments" else
      let vs := vs.map (·.val)
      if vs.any hasUndef then .stop "undef argument" else
      if vs.any isUnset then
        sfault E tgt ins b (.unsupported "use of a local before its definition") else
      if p.yieldShared && vs.any p.shared then .stop "call on shared memory" else
      if Monitor.isSincos name || Monitor.isFrexp name then
        .stop "approximate sincos/frexp output to private memory" else
      if s.sm.isEmpty || isNoopExt name then
        match ops.call s.ctx name rty vs m with
        | .ok (some v, m') =>
          snext ins { s with
            pc := s.pc + 1, regs := s.regs.setIfInBounds ins.dst (.conc v),
            steps := s.steps + 1, notes := s.notes ||| ins.note } m' b
        | .ok (none, m') => snext ins { s with
            pc := s.pc + 1, steps := s.steps + 1, notes := s.notes ||| 0 } m' b
        | .error e => sfault E tgt ins b e
      else match lifetimeDir name, (vs[1]? : Option Val) with
      | some false, some (.ptr _ _) =>
        match ops.call s.ctx name rty vs m with
        | .ok (none, m') => snext ins { s with
            pc := s.pc + 1, steps := s.steps + 1, notes := s.notes ||| 0 } m' b
        | .error e => sfault E tgt ins b e
        | _ => .stop "lifetime.end returned value"
      | some true, some (.ptr 0 q) =>
        if s.sm.all (·.alloc != q.alloc) then
          match ops.call s.ctx name rty vs m with
          | .ok (none, m') => snext ins { s with
              pc := s.pc + 1, steps := s.steps + 1, notes := s.notes ||| 0 } m' b
          | .error e => sfault E tgt ins b e
          | _ => .stop "lifetime.start returned value"
        else .stop "lifetime.start on allocation with symbolic slots"
      | _, _ => .stop "call while symbolic private memory is live"
    | .sync k rty args _ => ssync E tgt ins s m b k rty (args.map f)
    | .fence _ => sresume s m b ins none
    | .br e => sjump ins s m b e
    | .condbr c te fe => scondbr E tgt ins s m b (f c) te fe
    | .switch c dflt cases => sswitch E tgt ins s m b (f c) dflt cases
    | .fault e => sfault E tgt ins b e
    | .ret v => sret ops E tgt ins s m b v
    | _ => .stop "instruction not supported"

/-- Run until the claimed fault: its assumptions and condition. -/
def run : Nat → SThread → σ → B → Except String (B × Arg)
  | 0, _, _, _ => .error "step budget"
  | n + 1, s, m, b => match sstep ops p E tgt s m b with
    | .next s m b => run n s m b
    | .hit b c => .ok (b, c)
    | .stop why => .error why

end

/-- One more conjunct. -/
def B.conj (bc : B × Arg) (q : Arg) : B × Arg :=
  bc.1.node { op := .and, w := 1, a := bc.2, b := q }

/-- The formula: the conjunction of `c` and the assumptions. -/
def B.goal (b : B) (c : Arg) : Symb.Prog :=
  let r := b.path.foldl B.conj (b, c)
  { nodes := r.1.nodes, goal := r.2 }

/-- The claim that thread `t` reaches the fault within `n` steps, as a formula, and the input
node of each oracle answer. -/
def formula {σ : Type} (ops : Ops σ) (p : Eval.Prog) (E : Env) (tgt : Target) (n : Nat) (t : Thread)
    (m : σ) : Except String (Symb.Prog × Array Nat) :=
  if !t.stack.isEmpty then .error "the thread is in a call" else
  match run ops p E tgt n (SThread.ofThread t) m {} with
  | .error e => .error e
  | .ok (b, c) => if b.vars.toList.Nodup then .ok (b.goal c, b.vars) else .error "repeated input"

end AIRLean.Symb.SymEval
