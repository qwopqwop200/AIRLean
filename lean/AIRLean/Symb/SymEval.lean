import AIRLean.Symb.Formula
import AIRLean.Sem.Concrete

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
for every oracle; `concrete_sound_of_check` for the interpreter's primitives and a proof that
Lean's LRAT checker accepts.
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

def Env.inb (E : Env) (t : Ty) (q : Ptr) : Bool :=
  match E.size q.alloc with
  | some n => decide (0 ≤ q.off) && decide (q.off + E.bytes t ≤ n)
  | none => false

/-- What a load reads when it is known: in bounds, of known bytes. -/
def Env.read (E : Env) (t : Ty) (q : Ptr) : Option Val :=
  if E.inb t q then E.known t q else none

def Env.oob (E : Env) (t : Ty) (q : Ptr) : Bool :=
  match E.size q.alloc with
  | some n => decide (q.off < 0) || decide ((n : Int) < q.off + E.bytes t)
  | none => false

inductive Kind where
  | read | write | div
  deriving DecidableEq, Repr

/-- The finding: its kind and line. -/
structure Target where
  kind : Kind
  line : Nat

def kindOf : Fault → Option Kind
  | .oob _ _ _ _ w | .nullDeref w | .dead _ w => some (if w then .write else .read)
  | .constWrite .. => some .write
  | .divByZero | .divOverflow => some .div
  | _ => none

/-- The event is the claimed fault. -/
def Target.hit (tgt : Target) (E : Env) : ThreadEvent → Bool
  | .fault f l => l == tgt.line && kindOf f == some tgt.kind
  | .load ty (.ptr _ q) _ l => l == tgt.line && tgt.kind == .read && E.oob ty q
  | .store ty _ (.ptr _ q) _ l => l == tgt.line && tgt.kind == .write && E.oob ty q
  | _ => false

/-- An oracle's answer as a value of type `ty`. -/
def answer (ty : Ty) (x : UInt64) : Option Val :=
  match ty with
  | .int w => if 0 < w ∧ w ≤ 64 then some (.int w (x &&& mask w)) else none
  | .float k => some (.flt k x)
  | _ => none

def poisoned : Val → Bool
  | .poison _ => true
  | .vec es => es.attach.any fun ⟨e, _⟩ => poisoned e
  | .agg es => es.attach.any fun ⟨e, _⟩ => poisoned e
  | _ => false

/-! ## The concrete side -/

def nh : Hook Unit := fun _ _ _ _ => ()

/-- The instruction at the thread's pc. -/
def insAt (p : Eval.Prog) (fn pc : Nat) : PI := (p.fns.getD fn default).code.getD pc default

def approxIns (ins : PI) : Bool := ins.note &&& noteApprox != 0

/-- An approximate instruction's float result is `.flt k x`, any `x`. -/
def havoc (ins : PI) (x : UInt64) (t : Thread) : Thread :=
  if approxIns ins then
    match t.regs[ins.dst]? with
    | some (.flt k _) => { t with regs := t.regs.setIfInBounds ins.dst (.flt k x) }
    | _ => t
  else t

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
    | none => match answer ty (ans j) with
      | some v => .cont (resume t (some v)) m (j + 1)
      | none => .stop false
  | .store ty v (.ptr _ q) _ _ =>
    if E.inb ty q && !E.fixed q.alloc && !poisoned v then .cont (resume t none) m j
    else .stop false
  | .barrier .. | .fence .. => .cont (resume t none) m j
  | .simd _ ty .. => match answer ty (ans j) with
    | some v => .cont (resume t (some v)) m (j + 1)
    | none => .stop false
  | _ => .stop false

def cstep (t : Thread) (m : σ) (j : Nat) : CS σ :=
  match step ops p nh t m () with
  | .next t' m' _ => .cont (havoc (insAt p t.fn t.pc) (fa t.steps) t') m' j
  | .stop e t' m' _ => react E tgt ans e t' m' j

/-- Does the thread reach the fault within `n` steps? -/
def drive : Nat → Thread → σ → Nat → Bool
  | 0, _, _, _ => false
  | n + 1, t, m, j => match cstep ops p E tgt ans fa t m j with
    | .cont t m j => drive n t m j
    | .stop b => b

end

/-! ## Symbolic registers and the formula -/

/-- A register: a known value, a `w`-bit integer given by a formula operand, or a float of
unknown value. -/
inductive SV where
  | conc (v : Val)
  | int (w : Nat) (a : Arg)
  | flt (k : FKind)
  deriving Inhabited

/-- A thread with symbolic registers (no callers: calls are not supported). -/
structure SThread where
  ctx : ThreadCtx
  fn : Nat
  pc : Nat
  regs : Array SV
  allocs : List Val
  dst : Nat
  depth : Nat
  steps : Nat
  notes : UInt8
  pending : Nat

def SThread.ofThread (t : Thread) : SThread :=
  ⟨t.ctx, t.fn, t.pc, t.regs.map .conc, t.allocs, t.dst, t.depth, t.steps, t.notes, t.pending⟩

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
  | _ => false

def SV.unset : SV → Bool
  | .conc v => isUnset v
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
    else match b with
      | .undef _ => put (pure (undefOf pz)) 0
      | _ =>
        if hasPoison b || is.any hasPoison then put (pure pz) 0
        else put (ops.gep srcTy fl b (is.map choose)) (undefNote (is.any hasUndef))
  | .extractelement v i pz =>
    match f v, f i with
    | .vec es, iv => match iv with
      | .poison _ => put (pure pz) 0
      | _ => match indexOf iv with
        | some k => put (pure (es.getD k pz)) (undefNote (hasUndef iv))
        | none => fault (.unsupported "extractelement index")
    | _, _ => fault (.unsupported "extractelement of a non-vector")
  | .insertelement v e i pz =>
    match f v, f i with
    | .vec es, iv => match iv with
      | .poison _ => put (pure pz) 0
      | _ => match indexOf iv with
        | some k => put (pure (if k < es.size then .vec (es.set! k (f e)) else pz))
            (undefNote (hasUndef iv))
        | none => fault (.unsupported "insertelement index")
    | _, _ => fault (.unsupported "insertelement into a non-vector")
  | .shufflevector a b mask ud =>
    match f a, f b with
    | .vec as, .vec bs =>
      match shuffleVal as bs mask ud with
      | some v => put (pure v) 0
      | none => fault (.unsupported "shufflevector mask out of range")
    | _, _ => fault (.unsupported "shufflevector of non-vectors")
  | .extractvalue a idx => put (extractVal (f a) idx) 0
  | .insertvalue a e idx => put (insertVal (f a) idx (f e)) 0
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

/-- `havoc` on symbolic registers. -/
def havocS (ins : PI) (s : SThread) : SThread :=
  if approxIns ins then
    match s.regs[ins.dst]? with
    | some (.conc (.flt k _)) | some (.flt k) => s.withRegs (s.regs.setIfInBounds ins.dst (.flt k))
    | _ => s
  else s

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
  .next (havocS ins { s with
    pc := s.pc + 1, regs := s.regs.setIfInBounds ins.dst v, steps := s.steps + 1,
    notes := s.notes ||| (n ||| ins.note) }) m b

/-- A jump along edge `e`. -/
def sjump (ins : PI) (s : SThread) (m : σ) (b : B) (e : Edge) : SOut σ :=
  .next (havocS ins { s with
    pc := e.pc, regs := sApplyMoves s.regs e.moves, steps := s.steps + 1 }) m b

/-- Continue after an event the launch answers with `v` (`none`: no answer). -/
def sresume (s : SThread) (m : σ) (b : B) (ins : PI) (v : Option SV) : SOut σ :=
  let regs := match v with
    | some x => s.regs.setIfInBounds ins.dst x
    | none => s.regs
  .next { s with pc := s.pc + 1, regs, steps := s.steps + 1, pending := 0 } m b

/-- The answer of the oracle as a register of type `ty`. -/
def sanswer (ty : Ty) (b : B) : Option (B × SV) :=
  match ty with
  | .int w => if 0 < w ∧ w ≤ 64 then
      let (b, a) := b.fresh w
      some (b, .int w a)
    else none
  | .float k => some ((b.fresh 64).1, .flt k)
  | _ => none

/-- An integer instruction on `w`-bit formula operands. -/
def sibinW (ins : PI) (s : SThread) (m : σ) (b : B) (op : BinOp) (fl : Flags) (w : Nat)
    (xa ya : Arg) : SOut σ :=
  let f := Concrete.intFlags fl
  let simple (o : Symb.Op) : SOut σ :=
    let (b, r) := b.node { op := o, w, a := xa, b := ya }
    sput ins s m b (.int w r) 0
  match op with
  | .add => if f.nsw || f.nuw then .stop "nsw/nuw on unknown operands" else simple .add
  | .sub => if f.nsw || f.nuw then .stop "nsw/nuw on unknown operands" else simple .sub
  | .mul => if f.nsw || f.nuw then .stop "nsw/nuw on unknown operands" else simple .mul
  | .and => simple .and
  | .or => simple .or
  | .xor => simple .xor
  | .shl | .lshr | .ashr =>
    if f.nsw || f.nuw || f.exact then .stop "flags on unknown shift" else
    let (b, c) := b.node { op := .ult, w := 1, aw := w, a := ya, b := .imm w }
    if !b.bit c then .stop "poison shift" else
    let (b, r) := (b.assume c).node
      { op := match op with | .shl => .shl | .lshr => .lshr | _ => .ashr, w, a := xa, b := ya }
    sput ins s m b (.int w r) 0
  | .udiv | .urem | .sdiv | .srem =>
    if f.exact then .stop "exact on unknown operands" else
    let (b, z) := b.node { op := .eq, w := 1, aw := w, a := ya, b := .imm 0 }
    let (b, c) := match op with
      | .sdiv | .srem =>
        let (b, x1) := b.node { op := .eq, w := 1, aw := w, a := xa, b := intMinArg w }
        let (b, y1) := b.node { op := .eq, w := 1, aw := w, a := ya, b := onesArg w }
        let (b, ov) := b.node { op := .and, w := 1, a := x1, b := y1 }
        b.node { op := .or, w := 1, a := z, b := ov }
      | _ => (b, z)
    if b.bit c then
      if tgt.kind == .div && tgt.line == ins.line then .hit b c else .stop "division fault"
    else
    let (b, nc) := b.node { op := .not, w := 1, a := c }
    let (b, r) := (b.assume nc).node
      { op := match op with | .udiv => .udiv | .urem => .urem | .sdiv => .sdiv | _ => .srem,
        w, a := xa, b := ya }
    sput ins s m b (.int w r) 0
  | _ => .stop "float operation on integers"

/-- The width of an instruction on `x` and `y` with an unknown operand. -/
def SV.width2 (x y : SV) : Option Nat := x.width.orElse fun _ => y.width

/-- An integer instruction with an unknown operand. -/
def sibin (ins : PI) (s : SThread) (m : σ) (b : B) (op : BinOp) (fl : Flags) (x y : SV) :
    SOut σ :=
  match SV.width2 x y with
  | none => .stop "operands"
  | some w =>
    if !(0 < w ∧ w ≤ 64) then .stop "width" else
    match intArg w x, intArg w y with
    | some xa, some ya => sibinW tgt ins s m b op fl w xa ya
    | _, _ => .stop "operands"

/-- A comparison on `w`-bit formula operands. -/
def sicmpW (ins : PI) (s : SThread) (m : σ) (b : B) (pr : ICmp) (w : Nat) (xa ya : Arg) :
    SOut σ :=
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
  sput ins s m br.1 (.int 1 br.2) 0

/-- A comparison with an unknown operand. -/
def sicmp (ins : PI) (s : SThread) (m : σ) (b : B) (pr : ICmp) (x y : SV) : SOut σ :=
  match SV.width2 x y with
  | none => .stop "operands"
  | some w =>
    if !(0 < w ∧ w ≤ 64) then .stop "width" else
    match intArg w x, intArg w y with
    | some xa, some ya => sicmpW ins s m b pr w xa ya
    | _, _ => .stop "operands"

/-- An integer cast of an unknown operand. -/
def scast (ins : PI) (s : SThread) (m : σ) (b : B) (op : CastOp) (src dst : Ty) (x : SV) :
    SOut σ :=
  match src, dst, x with
  | .int w, .int v, .int w' xa =>
    if !(w' = w ∧ 0 < w ∧ w ≤ 64 ∧ 0 < v ∧ v ≤ 64) then .stop "cast widths" else
    match op with
    | .zext => if w < v then
        let (b, r) := b.node { op := .zext, w := v, aw := w, a := xa }
        sput ins s m b (.int v r) 0
      else .stop "zext widths"
    | .sext => if w < v then
        let (b, r) := b.node { op := .sext, w := v, aw := w, a := xa }
        sput ins s m b (.int v r) 0
      else .stop "sext widths"
    | .trunc => if v < w then
        let (b, r) := b.node { op := .extract 0, w := v, aw := w, a := xa }
        sput ins s m b (.int v r) 0
      else .stop "trunc widths"
    | _ => .stop "cast of an unknown integer"
  | _, _, _ => .stop "cast of an unknown value"

/-- `select` with an unknown operand. -/
def sselect (ins : PI) (s : SThread) (m : σ) (b : B) (c x y : SV) : SOut σ :=
  match c with
  | .conc (.int _ cb) => sput ins s m b (if cb &&& 1 != 0 then x else y) 0
  | .int 1 ca =>
    let w := (SV.width2 x y).getD 0
    match intArg w x, intArg w y with
    | some xa, some ya =>
      if 0 < w ∧ w ≤ 64 then
        let (b, r) := b.node { op := .ite, w, a := xa, b := ya, c := ca }
        sput ins s m b (.int w r) 0
      else .stop "select widths"
    | _, _ =>
      if b.bit ca then sput ins s m (b.assume ca) x 0
      else
        let (b, nc) := b.node { op := .not, w := 1, a := ca }
        sput ins s m (b.assume nc) y 0
  | _ => .stop "select condition"

def isFltOp : BinOp → Bool
  | .fadd | .fsub | .fmul | .fdiv | .frem => true
  | _ => false

/-- A value instruction with an unknown operand. -/
def ssym (ins : PI) (s : SThread) (m : σ) (b : B) : SOut σ :=
  let f := sfetch s.regs
  match ins.op with
  | .ibin op fl _ a c => sibin tgt ins s m b op fl (f a) (f c)
  | .icmp pr _ a c => sicmp ins s m b pr (f a) (f c)
  | .cast op _ src dst a _ => scast ins s m b op src dst (f a)
  | .select c a d _ => sselect ins s m b (f c) (f a) (f d)
  | .freeze a => match f a with
    | x@(.int ..) | x@(.flt _) => sput ins s m b x 0
    | _ => .stop "freeze"
  | .fbin op _ k a c =>
    if isFltOp op && (f a).isFlt k && (f c).isFlt k then sput ins s m b (.flt k) 0
    else .stop "float operation on unknown values"
  | .fneg _ k a => if (f a).isFlt k then sput ins s m b (.flt k) 0 else .stop "fneg"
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

/-- A load or store of shared memory, or a load of private memory. -/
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
          | none => match sanswer ty b with
            | some (b, x) => sresume s m b ins (some x)
            | none => .stop "load of an unknown value of this type"
        | _ => .stop "address"
      else match ops.load m ty ptr al with
        | .ok v => sput ins s m b (.conc v) 0
        | .error f => sfault E tgt ins b f
    | .error f => sfault E tgt ins b f
  | _ => .stop "unknown address"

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
      else match x with
        | .conc xv => match ops.store m ty xv ptr al with
          | .ok m' => .next (havocS ins { s with
              pc := s.pc + 1, steps := s.steps + 1, notes := s.notes ||| 0 }) m' b
          | .error f => sfault E tgt ins b f
        | _ => .stop "unknown value stored to private memory"
    | .error f => sfault E tgt ins b f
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
  | .simd .. => match sanswer rty b with
    | some (b, x) => sresume s m b ins (some x)
    | none => .stop "collective of this type"
  | .atomic _ => .stop "atomic"

def scount (regs : Array SV) : Option Opnd → R Nat
  | none => pure 1
  | some c => match sfetch regs c with
    | .conc x => countOf x
    | _ => throw (.unsupported "unknown alloca count")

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
    else ssym tgt ins s m b
  | none => match ins.op with
    | .load ty a al => sload ops p E tgt ins s m b ty a al
    | .store ty v a al => sstore ops p E tgt ins s m b ty v a al
    | .alloca ty cnt al =>
      match scount s.regs cnt with
      | .error e => sfault E tgt ins b e
      | .ok n => match ops.alloca m ty n al with
        | .ok (m', ptr) =>
          .next (havocS ins { s with
            pc := s.pc + 1, regs := s.regs.setIfInBounds ins.dst (.conc ptr),
            allocs := ptr :: s.allocs, steps := s.steps + 1 }) m' b
        | .error e => sfault E tgt ins b e
    | .ext name rty args =>
      let vs := args.map f
      if !vs.all (·.isConc) then .stop "call with unknown arguments" else
      let vs := vs.map (·.val)
      if vs.any hasUndef then .stop "undef argument" else
      if vs.any isUnset then
        sfault E tgt ins b (.unsupported "use of a local before its definition") else
      if p.yieldShared && vs.any p.shared then .stop "call on shared memory" else
      match ops.call s.ctx name rty vs m with
      | .ok (some v, m') =>
        .next (havocS ins { s with
          pc := s.pc + 1, regs := s.regs.setIfInBounds ins.dst (.conc v),
          steps := s.steps + 1, notes := s.notes ||| ins.note }) m' b
      | .ok (none, m') => .next (havocS ins { s with
          pc := s.pc + 1, steps := s.steps + 1, notes := s.notes ||| 0 }) m' b
      | .error e => sfault E tgt ins b e
    | .sync k rty args _ => ssync E tgt ins s m b k rty (args.map f)
    | .fence _ => sresume s m b ins none
    | .br e => sjump ins s m b e
    | .condbr c te fe => scondbr E tgt ins s m b (f c) te fe
    | .switch c dflt cases => sswitch E tgt ins s m b (f c) dflt cases
    | .fault e => sfault E tgt ins b e
    | .ret _ => .stop "the thread returns before the fault"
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
