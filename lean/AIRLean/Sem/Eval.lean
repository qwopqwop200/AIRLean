import Std.Data.HashMap
import AIRLean.Sem.Ops
import AIRLean.Sem.Events

/-!
# Single-thread evaluator

A small-step evaluator of one thread over `AIRLean.IR` syntax, generic over the primitive
operations (`Ops σ`, `σ` the memory state). The threadgroup scheduler runs each thread
with `run` until it yields a `ThreadEvent`, answers barriers, collectives, atomics and fences,
and continues it with `resume`. Under the scheduler the program has `Prog.yieldShared`: every
load, store and call that touches shared memory (a pointer of address space 1, 2 or 3) is an
event too, so `σ` holds only the thread's private memory (`Sem.GroupEval`).

**Prepared form.** `prepare` compiles a module once: the locals of each defined function are
numbered (register 0 is a scratch slot that instructions without a result write), every
operand is a register index or a constant value computed once, each function's non-phi
instructions are laid out in one array with block starts resolved to indices, and the phi
nodes of a block become per-edge parallel moves on the branches into it. Each barrier and
collective carries its site's scheduling key (`prioOf`: the block's reverse post-order index,
`rpoOf`, then the line, as `Machine.run_tg` orders sites) and which arguments are constants.
Anything that cannot
be compiled (an unknown local or label, an unsupported constant) becomes an instruction that
faults with `Fault.unsupported` when executed, so unexecuted code never stops a run.

**Semantics** (LLVM 14 LangRef):
* phi nodes on an edge are assigned in parallel: every source is read before any destination
  is written (`applyMoves`, theorems `applyMoves_get`, `applyMoves_other`, `phi_swap`);
* poison propagates through arithmetic, comparisons, casts, `select` and `getelementptr`;
  poison or undef in a branch or switch condition, an address, a divisor or an alloca count
  is `Fault.poisonUse`;
* undef used by an instruction is replaced by zero of its type (a deterministic choice) and
  the step reports `noteUndef`; `freeze` of poison or undef gives zero and reports it too, and
  so does a call of a declared function with undef arguments (`Machine.const_value`: zero);
  `phi`, `select` arms, `insertelement`/`insertvalue`, stores, arguments of defined functions and `ret` pass
  undef and poison through unchanged;
* an instruction whose result is approximate (`Ops.approx`) reports `noteApprox`;
* calls to defined functions push a frame (depth limit `Prog.maxDepth`); allocas are freed
  (`Ops.free`) when their function returns;
* each executed instruction other than a phi is one step; `run n` takes at most `n` steps
  (theorems `run_add`, `run_mono`: a budget only cuts a run short, it never changes how it
  ends).
-/

namespace AIRLean.Sem.Eval
open AIRLean.IR AIRLean.Sem

/-! ## Prepared programs -/

inductive Opnd where
  | reg (i : Nat)
  | const (v : Val)
  deriving Repr, Inhabited

/-- A control-flow edge: the target's first instruction and the phi moves `(dst, src)` of the
target block for this edge. -/
structure Edge where
  pc : Nat
  moves : List (Nat × Opnd)
  deriving Repr, Inhabited

/-- Calls that yield to the scheduler. `consts[i]`: argument `i` is a constant. -/
inductive Sync where
  | barrier (simd : Bool)
  | simd (name : String) (consts : Array Bool)
  | atomic (name : String)
  | fence
  deriving Repr, Inhabited

/-- A prepared instruction. Types are resolved (no `Ty.named` at the top). `pz` fields hold the
poison value of the result type, `ud` the undef value of a lane. -/
inductive POp where
  | ibin (op : BinOp) (fl : Flags) (lane : Ty) (a b : Opnd)
  | fbin (op : BinOp) (fl : Flags) (k : FKind) (a b : Opnd)
  | fneg (fl : Flags) (k : FKind) (a : Opnd)
  | icmp (p : ICmp) (lane : Ty) (a b : Opnd)
  | fcmp (p : FCmp) (fl : Flags) (k : FKind) (a b : Opnd)
  | freeze (a : Opnd)
  | select (c t f : Opnd) (pz : Val)
  | cast (op : CastOp) (fl : Flags) (src dst : Ty) (a : Opnd) (pz : Val)
  | gep (srcTy : Ty) (fl : Flags) (base : Opnd) (idx : Array Opnd) (pz : Val)
  | load (ty : Ty) (p : Opnd) (align : Option Nat)
  | store (ty : Ty) (v p : Opnd) (align : Option Nat)
  | alloca (ty : Ty) (count : Option Opnd) (align : Option Nat)
  /-- A call of the defined function with this index. -/
  | call (fn : Nat) (args : Array Opnd)
  | ext (name : String) (ret : Ty) (args : Array Opnd)
  /-- `prio`: the call site's scheduling key (`prioOf`). -/
  | sync (k : Sync) (ret : Ty) (args : Array Opnd) (prio : Nat)
  | br (e : Edge)
  | condbr (c : Opnd) (t f : Edge)
  | switch (c : Opnd) (dflt : Edge) (cases : Array (UInt64 × Edge))
  | ret (v : Option Opnd)
  | extractelement (v i : Opnd) (pz : Val)
  | insertelement (v e i : Opnd) (pz : Val)
  | shufflevector (a b : Opnd) (mask : Shuf) (ud : Val)
  | extractvalue (a : Opnd) (idx : List Nat)
  | insertvalue (a e : Opnd) (idx : List Nat)
  | atomicrmw (op : RmwOp) (ord : IR.Ordering) (ty : Ty) (p v : Opnd)
  | cmpxchg (succ fail : IR.Ordering) (weak : Bool) (ty : Ty) (p c n : Opnd)
  | fence (ord : IR.Ordering)
  | fault (f : Fault)
  deriving Repr, Inhabited

/-- Result-producing step notes (bits): an undef operand was replaced by zero; the result is
approximate; an approximate `llvm.*` math call carries `fast` or `afn` fast-math flags. -/
def noteUndef : UInt8 := 1
def noteApprox : UInt8 := 2
def noteFastMath : UInt8 := 16

structure PI where
  op : POp
  /-- The result register (0: none). -/
  dst : Nat := 0
  line : Nat
  /-- `noteApprox` if `Ops.approx` says so, else 0. -/
  note : UInt8 := 0
  deriving Repr

instance : Inhabited PI := ⟨{ op := .fault (.unsupported "pc out of range"), line := 0 }⟩

structure PFn where
  name : String
  nparams : Nat
  /-- Registers including the scratch register 0. -/
  nregs : Nat
  code : Array PI
  deriving Repr, Inhabited

structure Prog where
  fns : Array PFn
  names : Std.HashMap String Nat
  /-- Calls nested deeper than this fault with `Fault.unsupported`. -/
  maxDepth : Nat := 256
  /-- Stop at every access to shared memory (a pointer of address space other than 0) with a
  `load`, `store` or `call` event instead of calling `Ops.load`/`store`/`call`: the memory
  state `σ` is then thread-private (the threadgroup scheduler sets it, `Sem.GroupEval`). -/
  yieldShared : Bool := false
  /-- Allocations that are shared memory although a pointer to them has address space 0: a
  global declared in address space 0 (`Machine.setup` gives it an allocation of that space). -/
  sharedAlloc : Nat → Bool := fun _ => false

def Prog.find? (p : Prog) (name : String) : Option Nat := p.names.get? name

/-- Base allocation id for function pointer values (`fnPtrBase + fnIdx`, outside null `0` and
all memory allocation ids `firstId..2^24`). -/
def fnPtrBase : Nat := 1 <<< 28

/-- Sentinel allocation id for a declared-only (unlinked external) function whose address is taken:
distinct from null (`0`) and from every defined function (`≥ fnPtrBase`), so calling it stops
conservatively as an unresolved indirect call rather than a null dereference. -/
def unlinkedFnAlloc : Nat := fnPtrBase - 1

/-- Function pointer value for defined function index `fi`. -/
def fnPtrVal (fi : Nat) : Val := .ptr 0 ⟨fnPtrBase + fi, 0⟩

/-- Defined function index of pointer `q` in program `p`, if `q` is a valid function pointer. -/
def fnIdxOf? (p : Prog) (q : Ptr) : Option Nat :=
  if q.off == 0 && fnPtrBase ≤ q.alloc then
    let fi := q.alloc - fnPtrBase
    if fi < p.fns.size then some fi else none
  else none

/-! ## Threads -/

structure Frame where
  fn : Nat
  pc : Nat
  regs : Array Val
  /-- Pointers of this call's allocas, freed when it returns. -/
  allocs : List Val
  /-- The caller's register for the result (0: none). -/
  dst : Nat
  deriving Repr, Inhabited

/-- A thread: the current frame's fields inline (so that a step updates the thread and its
registers in place), then the callers. -/
structure Thread where
  ctx : ThreadCtx
  fn : Nat
  pc : Nat
  regs : Array Val
  allocs : List Val
  /-- The caller's register for the result (0: none). -/
  dst : Nat
  /-- Callers, innermost first. -/
  stack : List Frame
  depth : Nat
  steps : Nat
  /-- The union of all step notes so far. -/
  notes : UInt8
  /-- The register that receives the scheduler's answer to the last event (0: none). -/
  pending : Nat
  deriving Repr, Inhabited

/-- What a register holds before its instruction ran. Reading it is
`Fault.unsupported` (the IR breaks SSA dominance). -/
def unset : Val := .undef .label

/-- A trace hook: folded over every value an instruction produces, with its line and notes. -/
abbrev Hook (α : Type) := α → Nat → Val → UInt8 → α

/-- One step's outcome: `next` continues; `stop` is an event for the scheduler (for a fault,
the thread is left at the faulting instruction). From `run`, `next` means the step budget is
used up. -/
inductive Out (σ α : Type) where
  | next (t : Thread) (m : σ) (acc : α)
  | stop (e : ThreadEvent) (t : Thread) (m : σ) (acc : α)

/-! ## Values -/

@[inline] def fetch (regs : Array Val) : Opnd → Val
  | .reg i => regs.getD i unset
  | .const v => v

/-- Phi moves in parallel: every source is read first, then the destinations are written. -/
def writeAll (regs : Array Val) (vs : List (Nat × Val)) : Array Val :=
  vs.foldl (fun r dv => r.setIfInBounds dv.1 dv.2) regs

def applyMoves (regs : Array Val) : List (Nat × Opnd) → Array Val
  | [] => regs
  | [(d, s)] => regs.setIfInBounds d (fetch regs s)
  | [(d, s), (d', s')] =>
    let v := fetch regs s
    let v' := fetch regs s'
    (regs.setIfInBounds d v).setIfInBounds d' v'
  | ms => writeAll regs (ms.map fun ds => (ds.1, fetch regs ds.2))

def isUnset : Val → Bool
  | .undef .label => true
  | _ => false

/-- The value used for an undef of scalar type `t`. -/
def zeroLeaf : Ty → Option Val
  | .int w => if w ≤ 64 then some (.int w 0) else if w ≤ 128 then some (.wide w 0 0) else none
  | .float k => some (.flt k 0)
  | .ptr _ as => some (.ptr as Ptr.null)
  | _ => none

def chooseRec : Val → Val
  | .undef t => (zeroLeaf t).getD (.undef t)
  | .vec es => .vec (es.attach.map fun ⟨e, _⟩ => chooseRec e)
  | .agg es => .agg (es.attach.map fun ⟨e, _⟩ => chooseRec e)
  | v => v

/-- Replace undef (in a scalar, vector, or aggregate) by zero. -/
def choose : Val → Val
  | .undef t => (zeroLeaf t).getD (.undef t)
  | .vec es => .vec (es.map fun | .undef t => (zeroLeaf t).getD (.undef t) | e => e)
  | .agg es => chooseRec (.agg es)
  | v => v

theorem choose_agg (es : Array Val) : ∃ es', choose (.agg es) = .agg es' :=
  ⟨_, by unfold choose chooseRec; rfl⟩

def hasUndefRec : Val → Bool
  | .undef _ => true
  | .vec es | .agg es => es.attach.any fun ⟨e, _⟩ => hasUndefRec e
  | _ => false

def hasUndef : Val → Bool
  | .undef _ => true
  | .vec es => es.any fun | .undef _ => true | _ => false
  | .agg es => hasUndefRec (.agg es)
  | _ => false

def hasPoisonOrUndefRec : Val → Bool
  | .undef _ | .poison _ => true
  | .vec es | .agg es => es.attach.any fun ⟨e, _⟩ => hasPoisonOrUndefRec e
  | _ => false

def hasPoisonOrUndef : Val → Bool
  | .undef _ | .poison _ => true
  | .vec es => es.any fun | .undef _ | .poison _ => true | _ => false
  | .agg es => hasPoisonOrUndefRec (.agg es)
  | _ => false

def hasPoisonRec : Val → Bool
  | .poison _ => true
  | .vec es | .agg es => es.attach.any fun ⟨e, _⟩ => hasPoisonRec e
  | _ => false

def hasPoison : Val → Bool
  | .poison _ => true
  | .vec es => es.any fun | .poison _ => true | _ => false
  | .agg es => hasPoisonRec (.agg es)
  | _ => false

def isPoison : Val → Bool
  | .poison _ => true
  | _ => false

private def undefOfRec : Val → Val
  | .poison t => .undef t
  | .vec es => .vec (es.attach.map fun ⟨e, _⟩ => undefOfRec e)
  | .agg es => .agg (es.attach.map fun ⟨e, _⟩ => undefOfRec e)
  | v => v

/-- The undef value of the same shape as a poison value. -/
def undefOf : Val → Val
  | .poison t => .undef t
  | .vec es => .vec (es.map undefOf.lane)
  | .agg es => undefOfRec (.agg es)
  | v => v
where lane : Val → Val
  | .poison t => .undef t
  | v => v

theorem undefOf_agg (es : Array Val) : ∃ es', undefOf (.agg es) = .agg es' :=
  ⟨_, by unfold undefOf undefOfRec; rfl⟩

@[inline] def undefNote (b : Bool) : UInt8 := if b then noteUndef else 0

/-- Lane-wise application over two vectors of equal length, or once on scalars. -/
@[specialize] def lift2 (f : Val → Val → R Val) (x y : Val) : R Val :=
  match x, y with
  | .vec as, .vec bs =>
    if as.size == bs.size then
      .vec <$> (as.zip bs).mapM fun ab => f ab.1 ab.2
    else throw (.unsupported "vector operands of different lengths")
  | .vec _, _ | _, .vec _ => throw (.unsupported "vector and scalar operands")
  | _, _ => f x y

@[specialize] def lift1 (f : Val → R Val) : Val → R Val
  | .vec as => .vec <$> as.mapM f
  | x => f x

def isDiv : BinOp → Bool
  | .sdiv | .udiv | .srem | .urem => true
  | _ => false

def ibinLane {σ} (ops : Ops σ) (op : BinOp) (fl : Flags) (lane : Ty) (x y : Val) : R Val :=
  match x, y with
  | _, .poison _ | _, .undef _ => if isDiv op then throw (.poisonUse "divisor") else
      match y with
      | .poison _ => pure (.poison lane)
      | _ => match x with
        | .poison _ => pure (.poison lane)
        | _ => ops.ibin op fl lane (choose x) (choose y)
  | .poison _, .int _ 0 | .poison _, .wide _ 0 0 =>
      if isDiv op then throw .divByZero else pure (.poison lane)
  | .poison _, _ => pure (.poison lane)
  | _, _ => ops.ibin op fl lane (choose x) y

theorem ibinLane_poison_div_zero {σ} (ops : Ops σ) {op : BinOp} (hd : isDiv op = true)
    (fl : Flags) (lane ty : Ty) (w : Nat) :
    ibinLane ops op fl lane (.poison ty) (.int w 0) = .error .divByZero := by
  simp [ibinLane, hd]; rfl

theorem ibinLane_poison_div_zero_wide {σ} (ops : Ops σ) {op : BinOp} (hd : isDiv op = true)
    (fl : Flags) (lane ty : Ty) (w : Nat) :
    ibinLane ops op fl lane (.poison ty) (.wide w 0 0) = .error .divByZero := by
  simp [ibinLane, hd]; rfl

def icmpLane {σ} (ops : Ops σ) (p : ICmp) (lane : Ty) (x y : Val) : R Val :=
  match x, y with
  | .poison _, _ | _, .poison _ => pure (.poison (.int 1))
  | _, _ => match choose x, choose y with
    | a@(.ptr ..), b@(.ptr ..) => ops.pcmp p a b
    | a, b => ops.icmp p lane a b

def fbinLane {σ} (ops : Ops σ) (op : BinOp) (fl : Flags) (k : FKind) (x y : Val) : R Val :=
  match x, y with
  | .poison _, _ | _, .poison _ => pure (.poison (.float k))
  | _, _ => ops.fbin op fl k (choose x) (choose y)

def fcmpLane {σ} (ops : Ops σ) (p : FCmp) (fl : Flags) (k : FKind) (x y : Val) : R Val :=
  match x, y with
  | .poison _, _ | _, .poison _ => pure (.poison (.int 1))
  | _, _ => ops.fcmp p fl k (choose x) (choose y)

def laneOf : Ty → Ty
  | .vec _ e => e
  | t => t

def isPtrTy : Ty → Bool
  | .ptr .. => true
  | .vec _ (.ptr ..) => true
  | _ => false

/-- A cast between resolved types (shared by instructions and constant expressions). -/
def castVal {σ} (ops : Ops σ) (op : CastOp) (fl : Flags) (src dst : Ty) (pz x : Val) : R Val :=
  match op with
  | .bitcast =>
    if isPtrTy src && isPtrTy dst then pure x
    else match x with
      | .poison _ => pure pz
      | _ => ops.bitcast src dst (choose x)
  | _ =>
    let s := laneOf src
    let d := laneOf dst
    let f : Val → R Val := match op with
      | .zext | .sext | .trunc => ops.icast op s d
      | .ptrtoint | .inttoptr | .addrspacecast => ops.pcast op s d
      | _ => ops.fcast op fl s d
    lift1 (fun v => match v with
      | .poison _ => pure (.poison d)
      | _ => f (choose v)) x

def freezeValRec : Val → R Val
  | .poison t | .undef t => match zeroLeaf t with
    | some z => pure z
    | none => throw (.unsupported "freeze of a non-scalar poison")
  | .vec es => .vec <$> es.attach.mapM fun ⟨e, _⟩ => freezeValRec e
  | .agg es => .agg <$> es.attach.mapM fun ⟨e, _⟩ => freezeValRec e
  | v => pure v

def freezeVal : Val → R Val
  | .poison t | .undef t => match zeroLeaf t with
    | some z => pure z
    | none => throw (.unsupported "freeze of a non-scalar poison")
  | .vec es => .vec <$> es.mapM fun e => match e with
    | .poison t | .undef t => match zeroLeaf t with
      | some z => pure z
      | none => throw (.unsupported "freeze of a non-scalar poison")
    | e => pure e
  | .agg es => freezeValRec (.agg es)
  | v => pure v

def selectVal (c t f pz : Val) : R Val :=
  match c with
  | .int _ b => pure (if b &&& 1 != 0 then t else f)
  | .poison _ => pure pz
  | .undef _ => pure f
  | .vec cs => match t, f with
    | .vec ts, .vec fs =>
      if cs.size == ts.size && ts.size == fs.size then
        .vec <$> (List.range cs.size).toArray.mapM fun i => match cs[i]!, pz with
          | .int _ b, _ => pure (if b &&& 1 != 0 then ts[i]! else fs[i]!)
          | .undef _, _ => pure fs[i]!
          | .poison _, .vec ps => pure ps[i]!
          | _, _ => throw (.unsupported "select condition lane")
      else throw (.unsupported "select of vectors of different lengths")
    | _, _ => throw (.unsupported "vector select of non-vectors")
  | _ => throw (.unsupported "select condition")

/-- Lanes `i, …` of `shuffleVal` set in `out` (`keep`: see there). -/
def shuffleFill (as bs : Array Val) (mask : Array (Option Nat)) (ud : Val) (keep : Nat) (i : Nat)
    (out : Array Val) : Option (Array Val) :=
  if h : i < mask.size then
    match mask[i] with
    | some k =>
      if k < as.size then
        if keep == 2 && k == i then shuffleFill as bs mask ud keep (i + 1) out
        else shuffleFill as bs mask ud keep (i + 1) (out.set! i as[k]!)
      else if k < as.size + bs.size then
        if keep == 1 && k == as.size + i then shuffleFill as bs mask ud keep (i + 1) out
        else shuffleFill as bs mask ud keep (i + 1) (out.set! i bs[k - as.size]!)
      else none
    | none => shuffleFill as bs mask ud keep (i + 1) (if keep != 0 then out.set! i ud else out)
  else some out
termination_by mask.size - i

/-- `shufflevector as, bs, mask` (an undef mask lane gives `ud`); `none` when a mask lane is
out of range. Without concatenating the operands: the result starts as the operand whose lanes
it keeps in place (the last lane says which), or as `ud` everywhere, and the other lanes are set
(`simdgroup_matrix` fragments: `<64> <- <2>` and undef lanes, `<64> <- 2` lanes of one and 62
of the other, `<2> <- <64>`). -/
def shuffleValGen (as bs : Array Val) (mask : Array (Option Nat)) (ud : Val) : Option Val :=
  let n := as.size
  let sz := mask.size
  let last := mask[sz - 1]?.getD none
  -- 1: lanes of `bs` in place, 2: of `as`, 0: none
  let keep : Nat := if sz > 0 && sz == bs.size && last == some (n + sz - 1) then 1
    else if sz > 0 && sz == n && last == some (sz - 1) then 2 else 0
  let out : Array Val := if keep == 1 then bs else if keep == 2 then as
    else Array.replicate sz ud
  (shuffleFill as bs mask ud keep 0 out).map .vec

/-- `shuffleValGen` with the prepared mask: the base and the lanes to set are known when the
operands have the lane counts of their types. -/
def shuffleVal (as bs : Array Val) (sh : Shuf) (ud : Val) : Option Val :=
  if sh.inRange && as.size == sh.n1 && bs.size == sh.n2 then
    let base := if sh.keep == 1 then bs else if sh.keep == 2 then as
      else Array.replicate sh.mask.size ud
    some (.vec (sh.sets.foldl (fun out (i, m) => out.set! i (match m with
      | some k => if k < sh.n1 then as[k]! else bs[k - sh.n1]!
      | none => ud)) base))
  else shuffleValGen as bs sh.mask ud

/-- An `extractelement`/`insertelement` index: undef is 0; `none` for anything else. -/
def indexOf : Val → Option Nat
  | .int _ b => some b.toNat
  | v@(.undef _) => if isUnset v then none else some 0
  | _ => none

def extractVal : Val → List Nat → R Val
  | v, [] => pure v
  | .agg es, i :: is => if h : i < es.size then extractVal es[i] is
      else throw (.unsupported "extractvalue index out of range")
  | _, _ :: _ => throw (.unsupported "extractvalue of a non-aggregate")

def insertVal : Val → List Nat → Val → R Val
  | _, [], e => pure e
  | .agg es, i :: is, e => if h : i < es.size then do
        let x ← insertVal es[i] is e
        pure (.agg (es.set i x))
      else throw (.unsupported "insertvalue index out of range")
  | _, _ :: _, _ => throw (.unsupported "insertvalue of a non-aggregate")

/-- A pointer into shared memory that `p` hands to the scheduler. -/
@[inline] def Prog.shared (p : Prog) : Val → Bool
  | .ptr as q => p.yieldShared && (if p.sharedAlloc q.alloc then true else as != 0 && as != 4)
  | _ => false

/-- The pointer operand of a memory access. -/
def address (v : Val) : R Val :=
  match v with
  | .ptr .. => pure v
  | .poison _ | .undef .. =>
    if isUnset v then throw (.unsupported "use of a local before its definition")
    else throw (.poisonUse "address")
  | _ => throw (.unsupported "vector of pointers as an address")

/-! ## One step -/

section
variable {σ α : Type} (ops : Ops σ) (p : Prog) (hook : Hook α)

/-- Execute the instruction at the thread's pc. A faulting instruction counts as a step; the
thread is left at it. (Rebuilding the thread instead of returning `t` also lets the compiler
update `t`, its frame and its registers in place.) -/
@[inline] def step (t : Thread) (m : σ) (acc : α) : Out σ α :=
  match t with
  | ⟨ctx, fi, pc, regs, allocs, rdst, stack, depth, steps, notes, pend⟩ =>
  let ins := (p.fns.getD fi default).code.getD pc default
  let here : Thread := ⟨ctx, fi, pc, regs, allocs, rdst, stack, depth, steps + 1, notes, pend⟩
  let fault (f : Fault) : Out σ α := .stop (.fault f ins.line) here m acc
  let go (regs : Array Val) (m : σ) (n : UInt8) : Out σ α :=
    .next ⟨ctx, fi, pc + 1, regs, allocs, rdst, stack, depth, steps + 1, notes ||| n, pend⟩ m acc
  let jump (e : Edge) : Out σ α :=
    .next ⟨ctx, fi, e.pc, applyMoves regs e.moves, allocs, rdst, stack, depth, steps + 1,
      notes, pend⟩ m acc
  let put (r : R Val) (n : UInt8) : Out σ α :=
    match r with
    | .ok v =>
      let n := n ||| ins.note
      .next ⟨ctx, fi, pc + 1, regs.setIfInBounds ins.dst v, allocs, rdst, stack, depth,
        steps + 1, notes ||| n, pend⟩ m (hook acc ins.line v n)
    | .error f => fault f
  let unsetIn (vs : Array Val) : Bool := vs.any isUnset
  let yield (e : ThreadEvent) : Out σ α :=
    .stop e ⟨ctx, fi, pc + 1, regs, allocs, rdst, stack, depth, steps + 1, notes, ins.dst⟩ m acc
  match ins.op with
  | .ibin op fl lane a b =>
    let x := fetch regs a
    let y := fetch regs b
    match x, y with
    | .int .., .int .. => put (ops.ibin op fl lane x y) 0
    | _, _ => if isUnset x || isUnset y then fault (.unsupported "use of a local before its definition")
      else put (lift2 (ibinLane ops op fl lane) x y) (undefNote (hasUndef x || hasUndef y))
  | .icmp pr lane a b =>
    let x := fetch regs a
    let y := fetch regs b
    match x, y with
    | .int .., .int .. => put (ops.icmp pr lane x y) 0
    | _, _ => if isUnset x || isUnset y then fault (.unsupported "use of a local before its definition")
      else put (lift2 (icmpLane ops pr lane) x y) (undefNote (hasUndef x || hasUndef y))
  | .fbin op fl k a b =>
    let x := fetch regs a
    let y := fetch regs b
    match x, y with
    | .flt .., .flt .. => put (ops.fbin op fl k x y) 0
    | _, _ => if isUnset x || isUnset y then fault (.unsupported "use of a local before its definition")
      else put (lift2 (fbinLane ops op fl k) x y) (undefNote (hasUndef x || hasUndef y))
  | .fcmp pr fl k a b =>
    let x := fetch regs a
    let y := fetch regs b
    if isUnset x || isUnset y then fault (.unsupported "use of a local before its definition")
    else put (lift2 (fcmpLane ops pr fl k) x y) (undefNote (hasUndef x || hasUndef y))
  | .fneg fl k a =>
    let x := fetch regs a
    if isUnset x then fault (.unsupported "use of a local before its definition")
    else put (lift1 (fun v => match v with
      | .poison _ => pure (.poison (.float k))
      | _ => ops.fneg fl k (choose v)) x) (undefNote (hasUndef x))
  | .freeze a =>
    let x := fetch regs a
    if isUnset x then fault (.unsupported "use of a local before its definition")
    else put (freezeVal x) (undefNote (hasPoisonOrUndef x))
  | .select c a b pz =>
    let cv := fetch regs c
    if isUnset cv then fault (.unsupported "use of a local before its definition")
    else put (selectVal cv (fetch regs a) (fetch regs b) pz) (undefNote (hasUndef cv))
  | .cast op fl src dst a pz =>
    let x := fetch regs a
    if isUnset x then fault (.unsupported "use of a local before its definition")
    else put (castVal ops op fl src dst pz x) (undefNote (hasUndef x))
  | .gep srcTy fl base idx pz =>
    let b := fetch regs base
    let is := idx.map (fetch regs)
    if isUnset b || unsetIn is then fault (.unsupported "use of a local before its definition")
    else if isPoison b || is.any isPoison then put (pure pz) 0
    else match b with
      | .undef _ =>
        if is.any hasPoison then put (ops.gep srcTy fl b (is.map choose)) (undefNote (is.any hasUndef))
        else put (pure (undefOf pz)) 0
      | _ => put (ops.gep srcTy fl b (is.map choose)) (undefNote (is.any hasUndef))
  | .load ty a al =>
    match address (fetch regs a) with
    | .ok ptr =>
      if p.shared ptr then yield (.load ty ptr al ins.line) else put (ops.load m ty ptr al) 0
    | .error f => fault f
  | .store ty v a al =>
    let x := fetch regs v
    if isUnset x then fault (.unsupported "use of a local before its definition")
    else match address (fetch regs a) with
      | .ok ptr =>
        if p.shared ptr then yield (.store ty x ptr al ins.line) else
        match ops.store m ty x ptr al with
        | .ok m' => go regs m' 0
        | .error f => fault f
      | .error f => fault f
  | .alloca ty cnt al =>
    let n : R Nat := match cnt with
      | none => pure 1
      | some c => match fetch regs c with
        | .int _ b => pure b.toNat
        | x => if isUnset x then throw (.unsupported "use of a local before its definition")
          else throw (.poisonUse "alloca count")
    match n with
    | .error f => fault f
    | .ok n => match ops.alloca m ty n al with
      | .ok (m', ptr) =>
        .next ⟨ctx, fi, pc + 1, regs.setIfInBounds ins.dst ptr, ptr :: allocs, rdst, stack,
          depth, steps + 1, notes, pend⟩ m' (hook acc ins.line ptr 0)
      | .error f => fault f
  | .call g args =>
    if depth ≥ p.maxDepth then fault (.unsupported s!"call depth above {p.maxDepth}")
    else
      let callee := p.fns.getD g default
      let init := (Array.replicate callee.nregs unset)
      let fregs := (List.range args.size).foldl
        (fun r i => r.setIfInBounds (i + 1) (fetch regs args[i]!)) init
      .next ⟨ctx, g, 0, fregs, [], ins.dst, ⟨fi, pc + 1, regs, allocs, rdst⟩ :: stack,
        depth + 1, steps + 1, notes, pend⟩ m acc
  | .ext name rty args =>
    let vs := args.map (fetch regs)
    if unsetIn vs then fault (.unsupported "use of a local before its definition") else
    if name == "airlean.function_table_entry_not_set" then
      fault (.nullDeref false)
    else if name == "airlean.indirect_call" then
      match (vs[0]? : Option Val) with
      | some (.ptr _ q) =>
        if q.alloc == 0 && q.off == 0 then
          fault (.nullDeref false)
        else match fnIdxOf? p q with
        | some g =>
          if depth ≥ p.maxDepth then fault (.unsupported s!"call depth above {p.maxDepth}")
          else
            let callee := p.fns.getD g default
            let callArgs := vs.extract 1 vs.size
            if callee.nparams != callArgs.size then
              fault (.unsupported s!"call of @{callee.name} with {callArgs.size} arguments")
            else
              let init := Array.replicate callee.nregs unset
              let fregs := (List.range callArgs.size).foldl
                (fun r i => r.setIfInBounds (i + 1) callArgs[i]!) init
              .next ⟨ctx, g, 0, fregs, [], ins.dst, ⟨fi, pc + 1, regs, allocs, rdst⟩ :: stack,
                depth + 1, steps + 1, notes, pend⟩ m acc
        | none => fault (.unsupported s!"call of @{name}")
      | _ => fault (.unsupported s!"call of @{name}")
    else
    if p.yieldShared && vs.any p.shared then yield (.call name rty vs ins.line) else
    -- undef arguments are zero (a `simdgroup_matrix` value's undef lanes are not read)
    let ud := !name.startsWith "air.simdgroup_matrix" && vs.any hasUndef
    match ops.call ctx name rty (if ud then vs.map choose else vs) m with
    | .ok (some v, m') =>
      let n := ins.note ||| undefNote ud
      .next ⟨ctx, fi, pc + 1, regs.setIfInBounds ins.dst v, allocs, rdst, stack, depth,
        steps + 1, notes ||| n, pend⟩ m' (hook acc ins.line v n)
    | .ok (none, m') => go regs m' (undefNote ud)
    | .error f => fault f
  | .sync k rty args prio =>
    let vs := args.map (fetch regs)
    if unsetIn vs then fault (.unsupported "use of a local before its definition") else
    match k with
    | .barrier simd => yield (.barrier simd vs prio ins.line)
    | .simd name consts => yield (.simd name rty vs consts prio ins.line)
    | .fence => yield (.fence none vs ins.line)
    | .atomic name =>
      let (ptrVal, argVals) :=
        if name.startsWith "air.store.system_coherent." || name.startsWith "air.store.device_coherent." then
          (vs.getD 1 unset, #[vs.getD 0 unset])
        else (vs.getD 0 unset, vs.extract 1 vs.size)
      match address ptrVal with
      | .ok ptr => yield (.atomic (.air name) rty ptr argVals ins.line)
      | .error f => fault f
  | .atomicrmw op ord ty a v =>
    match address (fetch regs a) with
    | .ok ptr => yield (.atomic (.rmw op ord) ty ptr #[fetch regs v] ins.line)
    | .error f => fault f
  | .cmpxchg s f w ty a c n =>
    match address (fetch regs a) with
    | .ok ptr => yield (.atomic (.cmpxchg s f w) ty ptr #[fetch regs c, fetch regs n] ins.line)
    | .error e => fault e
  | .fence ord => yield (.fence (some ord) #[] ins.line)
  | .br e => jump e
  | .condbr c te fe =>
    match fetch regs c with
    | .int _ b => jump (if b &&& 1 != 0 then te else fe)
    | x => if isUnset x then fault (.unsupported "use of a local before its definition")
      else fault (.poisonUse "branch condition")
  | .switch c dflt cases =>
    match fetch regs c with
    | .int _ b => jump ((cases.find? (·.1 == b)).elim dflt (·.2))
    | .wide _ lo hi => jump (if hi == 0 then (cases.find? (·.1 == lo)).elim dflt (·.2) else dflt)
    | x => if isUnset x then fault (.unsupported "use of a local before its definition")
      else fault (.poisonUse "switch condition")
  | .ret v =>
    let rv := v.map (fetch regs)
    if rv.any isUnset then fault (.unsupported "use of a local before its definition") else
    let m' := allocs.foldl ops.free m
    match stack with
    | [] =>
      let acc := match rv with
        | some x => hook acc ins.line x 0
        | none => acc
      .stop (.done rv) ⟨ctx, fi, pc, regs, [], rdst, [], depth, steps + 1, notes, pend⟩ m' acc
    | ⟨cf, cpc, cregs, calloc, cdst⟩ :: rest =>
      let cregs := match rv with
        | some x => cregs.setIfInBounds rdst x
        | none => cregs
      let acc := match rv with
        | some x => hook acc ins.line x 0
        | none => acc
      .next ⟨ctx, cf, cpc, cregs, calloc, cdst, rest, depth - 1, steps + 1, notes, pend⟩ m' acc
  | .extractelement v i pz =>
    match fetch regs v, fetch regs i with
    | .vec es, iv => match iv with
      | .poison _ => put (pure pz) 0
      | _ => match indexOf iv with
        | some k => put (pure (es.getD k pz)) (undefNote (hasUndef iv))
        | none => fault (.unsupported "extractelement index")
    | _, _ => fault (.unsupported "extractelement of a non-vector")
  | .insertelement v e i pz =>
    let vv := fetch regs v
    let ev := fetch regs e
    let iv := fetch regs i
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
    match fetch regs a, fetch regs b with
    | .vec as, .vec bs =>
      match shuffleVal as bs mask ud with
      | some v => put (pure v) 0
      | none => fault (.unsupported "shufflevector mask out of range")
    | _, _ => fault (.unsupported "shufflevector of non-vectors")
  | .extractvalue a idx => put (extractVal (fetch regs a) idx) 0
  | .insertvalue a e idx =>
    let av := fetch regs a
    let ev := fetch regs e
    if isUnset av || isUnset ev then fault (.unsupported "use of a local before its definition")
    else put (insertVal av idx ev) 0
  | .fault f => fault f

end


/-! ## Preparing a module -/

def valTy : Value → Ty
  | .local _ t | .global _ t | .int t _ | .float t _ | .null t | .undef t | .poison t
  | .zero t | .agg t _ | .cexpr t _ => t
  | .md _ => .metadata

def isScalar : Ty → Bool
  | .int _ | .float _ | .ptr .. => true
  | _ => false

def undefLeaf (t : Ty) : Option Val := if isScalar t then some (.undef t) else none
def poisonLeaf (t : Ty) : Option Val := if isScalar t then some (.poison t) else none

/-- `x` as a `w`-bit two's complement pattern. -/
def intBits (w : Nat) (x : Int) : UInt64 := UInt64.ofNat (x % ((2 : Int) ^ w)).toNat

def isTerm : Op → Bool
  | .br _ | .condbr .. | .switch .. | .ret _ | .unreachable => true
  | _ => false

def isPhi : Op → Bool
  | .phi _ => true
  | _ => false

/-- How a call of a declared function with arguments `args` is executed. -/
def syncOf (callee : String) (args : Array Opnd) : Option Sync :=
  if callee.startsWith "air.wg.barrier" then some (.barrier false)
  else if callee.startsWith "air.simdgroup.barrier" then some (.barrier true)
  else if callee.startsWith "air.simd_" || callee.startsWith "air.quad_" ||
      callee.startsWith "air.simdgroup_matrix_8x8_multiply_accumulate" then
    some (.simd callee (args.map fun | .const _ => true | .reg _ => false))
  else if callee.startsWith "air.atomic.fence" then some .fence
  else if callee.startsWith "air.atomic." ||
      callee.startsWith "air.load.system_coherent." ||
      callee.startsWith "air.store.system_coherent." ||
      callee.startsWith "air.load.device_coherent." ||
      callee.startsWith "air.store.device_coherent." then some (.atomic callee)
  else none

/-- The scheduling key of a call site in a block with reverse-post-order index `rpo` at `line`:
`(rpo, line)` ordered lexicographically, as `Machine.run_tg`'s `(blk.fn.rpo[blk], line)`. -/
def prioOf (rpo line : Nat) : Nat := rpo * 2 ^ 32 + line

/-- Successor block labels of a terminator, in `compile.py`'s `succs` order. -/
def succLabels : Op → List String
  | .br t => [t]
  | .condbr _ t e => [t, e]
  | .switch _ d cases => d :: cases.map (·.2)
  | _ => []

/-- The reverse-post-order index of each block (blocks unreachable from block 0 get 0), by the
depth-first search of `compile.py` (`compute_ipdom`): successors in order, a block is numbered
when its last successor is done. -/
def rpoOf (succ : Array (List Nat)) : Array Nat := Id.run do
  let n := succ.size
  if n = 0 then return #[]
  let mut seen := (Array.replicate n false).set! 0 true
  let mut post : Array Nat := #[]
  let mut stack : List (Nat × List Nat) := [(0, succ[0]!)]
  -- every round pushes or pops a block: at most `2 n` rounds
  for _ in [0:2 * n + 1] do
    match stack with
    | [] => break
    | (v, rest) :: up =>
      match rest.dropWhile (fun s => seen[s]!) with
      | s :: rest' =>
        seen := seen.set! s true
        stack := (s, succ[s]!) :: (v, rest') :: up
      | [] =>
        post := post.push v
        stack := up
  let mut rpo := Array.replicate n 0
  for i in [0:post.size] do
    rpo := rpo.set! post[post.size - 1 - i]! i
  return rpo

section prepare
variable {σ : Type} (ops : Ops σ) (mod : Module) (globals : String → Option Val)

/-- The value of type `ty` whose scalars are `leaf t` (zero, undef or poison). -/
def build (leaf : Ty → Option Val) : Nat → Ty → R Val
  | 0, _ => throw (.unsupported "type nesting too deep")
  | n + 1, ty => match mod.resolve ty with
    | .vec k e => match leaf (mod.resolve e) with
      | some l => pure (.vec (Array.replicate k l))
      | none => throw (.unsupported "vector element type")
    | .arr k e => do
      let l ← build leaf n e
      pure (.agg (Array.replicate k l))
    | .struct fs _ => do pure (.agg (← fs.mapM (build leaf n)).toArray)
    | t => match leaf t with
      | some l => pure l
      | none => throw (.unsupported "constant of a non-value type")

def poisonOf (ty : Ty) : R Val := build mod poisonLeaf 32 ty

/-- A constant operand, computed once. -/
def constVal : Nat → Value → R Val
  | 0, _ => throw (.unsupported "constant nesting too deep")
  | n + 1, v => match v with
    | .int ty x => match mod.resolve ty with
      | .int w =>
        if 1 ≤ w ∧ w ≤ 64 then pure (.int w (intBits w x))
        else if 64 < w ∧ w ≤ 128 then pure (wideOfInt w x)
        else throw (.unsupported s!"i{w} constant")
      | _ => throw (.unsupported "integer constant type")
    | .float ty bits => match mod.resolve ty with
      | .float k => pure (.flt k (UInt64.ofNat bits))
      | _ => throw (.unsupported "float constant type")
    | .null ty => match mod.resolve ty with
      | .ptr _ as => pure (.ptr as Ptr.null)
      | _ => throw (.unsupported "null constant type")
    | .undef ty => build mod undefLeaf 32 ty
    | .poison ty => poisonOf mod ty
    | .zero ty => build mod zeroLeaf 32 ty
    | .agg ty es => do
      let vs := (← es.mapM (constVal n)).toArray
      match mod.resolve ty with
      | .vec .. => pure (.vec vs)
      | _ => pure (.agg vs)
    | .global g _ => match globals g with
      | some p => pure p
      | none => throw (.unsupported s!"global @{g}")
    | .cexpr _ (.gep src ib base idx) => do
      let b ← constVal n base
      let is ← idx.mapM (constVal n)
      ops.gep (mod.resolve src) (if ib then ["inbounds"] else []) b is.toArray
    | .cexpr ty (.cast op x) => do
      let some c := castop? op | throw (.unsupported s!"constant expression {op}")
      let xv ← constVal n x
      castVal ops c [] (mod.resolve (valTy x)) (mod.resolve ty) (← poisonOf mod ty) xv
    -- binary, compare and select constant expressions: through the same lane functions as the
    -- instructions
    | .cexpr _ (.bin op fl a b) => do
      let x ← constVal n a
      let y ← constVal n b
      match op, laneOf (mod.resolve (valTy a)) with
      | .fadd, .float k | .fsub, .float k | .fmul, .float k | .fdiv, .float k | .frem, .float k =>
        lift2 (fbinLane ops op fl k) x y
      | .fadd, _ | .fsub, _ | .fmul, _ | .fdiv, _ | .frem, _ =>
        throw (.unsupported "float constant expression on a non-float type")
      | _, lane => lift2 (ibinLane ops op fl lane) x y
    | .cexpr _ (.icmp p a b) => do
      lift2 (icmpLane ops p (laneOf (mod.resolve (valTy a)))) (← constVal n a) (← constVal n b)
    | .cexpr _ (.fcmp p a b) => do
      match laneOf (mod.resolve (valTy a)) with
      | .float k => lift2 (fcmpLane ops p [] k) (← constVal n a) (← constVal n b)
      | _ => throw (.unsupported "fcmp constant expression on a non-float type")
    | .cexpr ty (.select c a b) => do
      selectVal (← constVal n c) (← constVal n a) (← constVal n b) (← poisonOf mod ty)
    | .md _ => pure (.undef .metadata)
    | .local .. => throw (.unsupported "local in a constant")

/-- Defined functions by name: index and parameter count. -/
def fnTable : Std.HashMap String (Nat × Nat) :=
  ((mod.functions.filter (!·.isDecl)).foldl
    (fun (acc : Std.HashMap String (Nat × Nat) × Nat) f =>
      (acc.1.insert f.name (acc.2, f.params.length), acc.2 + 1)) (∅, 0)).1

def prepFn (fns : Std.HashMap String (Nat × Nat)) (f : Function) : PFn := Id.run do
  -- registers: 0 scratch, then parameters, then results in order
  let mut regMap : Std.HashMap String Nat := ∅
  let mut nr := 1
  for prm in f.params do
    regMap := regMap.insert prm.name nr
    nr := nr + 1
  for b in f.blocks do
    for ins in b.instrs do
      if let some r := ins.res then
        regMap := regMap.insert r nr
        nr := nr + 1
  let regOf (r : Option String) : Nat := (r.bind regMap.get?).getD 0
  -- layout: the non-phi instructions of each block, a fault appended to an unterminated one
  let nphis (b : Block) : Nat := (b.instrs.toList.takeWhile (isPhi ·.op)).length
  let mut starts : Array Nat := #[]
  let mut labels : Std.HashMap String Nat := ∅
  let mut pc := 0
  for b in f.blocks do
    labels := labels.insert b.label starts.size
    starts := starts.push pc
    let terminated := b.instrs.back?.any (isTerm ·.op)
    pc := pc + (b.instrs.size - nphis b) + (if terminated then 0 else 1)
  let opnd (v : Value) : R Opnd := match v with
    | .local n _ => match regMap.get? n with
      | some i => pure (.reg i)
      | none => throw (.unsupported s!"undefined local %{n}")
    | _ => .const <$> constVal ops mod globals 64 v
  let edge (src dst : String) : R Edge := do
    let some bi := labels.get? dst | throw (.unsupported s!"unknown label %{dst}")
    let b := f.blocks[bi]!
    let moves ← (b.instrs.toList.takeWhile (isPhi ·.op)).mapM fun phi => match phi.op with
      | .phi inc => match inc.find? (·.2 == src) with
        | some (v, _) => do pure (regOf phi.res, ← opnd v)
        | none => throw (.unsupported s!"phi without an incoming value for %{src}")
      | _ => throw (.unsupported "phi")
    pure ⟨starts[bi]!, moves⟩
  let lane (v : Value) : Ty := laneOf (mod.resolve (valTy v))
  let succ : Array (List Nat) := f.blocks.map fun b =>
    ((b.instrs.back?.map (succLabels ·.op)).getD []).filterMap labels.get?
  let rpo := rpoOf succ
  let prepOp (lbl : String) (ins : Instr) : R POp := do
    let rty := mod.resolve ins.ty
    match ins.op with
    | .bin op a b => match op with
      | .fadd | .fsub | .fmul | .fdiv | .frem => match lane a with
        | .float k => pure (.fbin op ins.flags k (← opnd a) (← opnd b))
        | _ => throw (.unsupported "float operation on a non-float type")
      | _ => pure (.ibin op ins.flags (lane a) (← opnd a) (← opnd b))
    | .fneg a => match lane a with
      | .float k => pure (.fneg ins.flags k (← opnd a))
      | _ => throw (.unsupported "fneg on a non-float type")
    | .freeze a => pure (.freeze (← opnd a))
    | .icmp pr a b => pure (.icmp pr (lane a) (← opnd a) (← opnd b))
    | .fcmp pr a b => match lane a with
      | .float k => pure (.fcmp pr ins.flags k (← opnd a) (← opnd b))
      | _ => throw (.unsupported "fcmp on a non-float type")
    | .select c t e => pure (.select (← opnd c) (← opnd t) (← opnd e) (← poisonOf mod rty))
    | .cast op v dst =>
      pure (.cast op ins.flags (mod.resolve (valTy v)) (mod.resolve dst) (← opnd v)
        (← poisonOf mod dst))
    | .phi _ => throw (.unsupported "phi after a non-phi instruction")
    | .gep src base idx =>
      pure (.gep (mod.resolve src) ins.flags (← opnd base) (← idx.mapM opnd).toArray
        (← poisonOf mod rty))
    | .load ty ptr al => pure (.load (mod.resolve ty) (← opnd ptr) al)
    | .store v ptr al => pure (.store (mod.resolve (valTy v)) (← opnd v) (← opnd ptr) al)
    | .alloca ty cnt al => pure (.alloca (mod.resolve ty) (← cnt.mapM opnd) al)
    | .call callee _ args _ => do
      let as := (← args.mapM opnd).toArray
      match fns.get? callee with
      | some (g, np) =>
        if np == as.size then pure (.call g as)
        else throw (.unsupported s!"call of @{callee} with {as.size} arguments")
      | none => match syncOf callee as with
        | some k => pure (.sync k rty as (prioOf (rpo.getD (labels.getD lbl 0) 0) ins.line))
        | none => pure (.ext callee rty as)
    | .br t => pure (.br (← edge lbl t))
    | .condbr c t e => pure (.condbr (← opnd c) (← edge lbl t) (← edge lbl e))
    | .switch c d cases =>
      let w := match lane c with | .int w => w | _ => 64
      if w > 64 then
        if cases.any (fun kl => kl.1 < 0 || kl.1 ≥ 2 ^ 64) then
          throw (.unsupported s!"switch on i{w} case outside 64 bits")
        else
          pure (.switch (← opnd c) (← edge lbl d)
            (← cases.mapM fun kl => do pure (UInt64.ofNat kl.1.toNat, ← edge lbl kl.2)).toArray)
      else
        pure (.switch (← opnd c) (← edge lbl d)
          (← cases.mapM fun kl => do pure (intBits w kl.1, ← edge lbl kl.2)).toArray)
    | .ret v => pure (.ret (← v.mapM opnd))
    | .unreachable => pure (.fault .unreachable)
    | .extractelement v i => pure (.extractelement (← opnd v) (← opnd i) (← poisonOf mod rty))
    | .insertelement v e i =>
      pure (.insertelement (← opnd v) (← opnd e) (← opnd i) (← poisonOf mod rty))
    | .shufflevector a b mask =>
      let ud := match undefLeaf (laneOf rty) with
        | some u => u
        | none => unset
      let lanes (v : Value) : Nat := match mod.resolve (valTy v) with
        | .vec n _ => n
        | _ => 0
      pure (.shufflevector (← opnd a) (← opnd b) (Shuf.make mask.toArray (lanes a) (lanes b)) ud)
    | .extractvalue a idx => pure (.extractvalue (← opnd a) idx)
    | .insertvalue a e idx => pure (.insertvalue (← opnd a) (← opnd e) idx)
    | .atomicrmw op ptr v ord => pure (.atomicrmw op ord rty (← opnd ptr) (← opnd v))
    | .cmpxchg ptr c n s fl w => pure (.cmpxchg s fl w rty (← opnd ptr) (← opnd c) (← opnd n))
    | .fence ord => pure (.fence ord)
  let mut code : Array PI := #[]
  for b in f.blocks do
    for ins in b.instrs.extract (nphis b) b.instrs.size do
      let op := match prepOp b.label ins with
        | .ok o => o
        | .error e => .fault e
      let isFastLlvm : Bool := match ins.op with
        | .call callee _ _ _ =>
          callee.startsWith "llvm." && (ins.flags.contains "fast" || ins.flags.contains "afn")
        | _ => false
      let approxNote : UInt8 := if ops.approx ins then noteApprox else 0
      let fmNote : UInt8 := if approxNote != 0 && isFastLlvm then noteFastMath else 0
      code := code.push { op, dst := regOf ins.res, line := ins.line,
                          note := approxNote ||| fmNote }
    if !(b.instrs.back?.any (isTerm ·.op)) then
      code := code.push { op := .fault (.unsupported s!"block %{b.label} without a terminator"),
                          line := (b.instrs.back?.map (·.line)).getD f.line }
  return { name := f.name, nparams := f.params.length, nregs := nr, code }

/-- Compile the defined functions of `mod`. `globals` gives the address of each global
variable (the memory was set up with them before). -/
def prepare : Prog :=
  let fns := fnTable mod
  let defs := (mod.functions.filter (!·.isDecl)).toArray
  let globals' (n : String) : Option Val :=
    match fns.get? n with
    | some (fi, _) => some (fnPtrVal fi)
    | none => globals n
  { fns := defs.map (prepFn ops mod globals' fns), names := fns.fold (fun m k v => m.insert k v.1) ∅ }

end prepare

/-! ## Runs -/

/-- Run at most `n` steps. `.next` means the budget ran out before an event. -/
@[specialize ops hook] def run {σ α} (ops : Ops σ) (p : Prog) (hook : Hook α) : Nat → Thread → σ → α → Out σ α
  | 0, t, m, acc => .next t m acc
  | n + 1, t, m, acc => match step ops p hook t m acc with
    | .next t m acc => run ops p hook n t m acc
    | o@(.stop ..) => o

/-- A thread entering function `fn` with `args`. -/
def start (p : Prog) (ctx : ThreadCtx) (fn : Nat) (args : Array Val) : R Thread := do
  let some f := p.fns[fn]? | throw (.unsupported s!"function index {fn}")
  unless f.nparams == args.size do throw (.unsupported s!"{f.name}: {args.size} arguments")
  let regs := (List.range args.size).foldl (fun r i => r.setIfInBounds (i + 1) args[i]!)
    (Array.replicate f.nregs unset)
  pure ⟨ctx, fn, 0, regs, [], 0, [], 0, 0, 0, 0⟩

/-- Continue after the scheduler answered an event: `v` is the instruction's result. -/
def resume (t : Thread) (v : Option Val) : Thread :=
  match t, v with
  | ⟨ctx, fi, pc, regs, allocs, rdst, stack, depth, steps, notes, pend⟩, some x =>
    ⟨ctx, fi, pc, regs.setIfInBounds pend x, allocs, rdst, stack, depth, steps, notes, 0⟩
  | t, none => { t with pending := 0 }

/-- `run` with a budget fault: the event that stopped the thread, or `Fault.budget`. -/
@[specialize ops hook] def runEvent {σ α} (ops : Ops σ) (p : Prog) (hook : Hook α) (n : Nat) (t : Thread) (m : σ)
    (acc : α) : ThreadEvent × Thread × σ × α :=
  match run ops p hook n t m acc with
  | .next t m acc => (.fault .budget 0, t, m, acc)
  | .stop e t m acc => (e, t, m, acc)

/-! ## Theorems -/

/-- Splitting a budget: running `n + k` steps is running `n`, then `k` more if no event came. -/
theorem run_add {σ α} (ops : Ops σ) (p : Prog) (hook : Hook α) (n k : Nat) (t : Thread) (m : σ)
    (acc : α) :
    run ops p hook (n + k) t m acc = match run ops p hook n t m acc with
      | .next t m acc => run ops p hook k t m acc
      | o => o := by
  induction n generalizing t m acc with
  | zero => simp [run]
  | succ n ih =>
    rw [Nat.succ_add]
    simp only [run]
    cases step ops p hook t m acc with
    | next t m acc => exact ih t m acc
    | stop => rfl

/-- A larger budget never changes how a run ends: the budget only cuts runs short. -/
theorem run_mono {σ α} (ops : Ops σ) (p : Prog) (hook : Hook α) {n : Nat} (k : Nat)
    {t : Thread} {m : σ} {acc : α} {e : ThreadEvent} {t' : Thread} {m' : σ} {acc' : α}
    (h : run ops p hook n t m acc = .stop e t' m' acc') :
    run ops p hook (n + k) t m acc = .stop e t' m' acc' := by
  rw [run_add, h]

/-- The trace hook only observes: with any hook, a run ends with the same event, thread and
memory as with any other. -/
def Out.forget {σ α} : Out σ α → Option ThreadEvent × Thread × σ
  | .next t m _ => (none, t, m)
  | .stop e t m _ => (some e, t, m)

theorem step_hook_irrelevant {σ α β} (ops : Ops σ) (p : Prog) (h₁ : Hook α) (h₂ : Hook β)
    (t : Thread) (m : σ) (a : α) (b : β) :
    (step ops p h₁ t m a).forget = (step ops p h₂ t m b).forget := by
  unfold step
  dsimp only
  repeat' (first | rfl | split)

/-- The trace hook only observes: whatever the hook, a run ends with the same event, thread and
memory. -/
theorem run_hook_irrelevant {σ α β} (ops : Ops σ) (p : Prog) (h₁ : Hook α) (h₂ : Hook β)
    (n : Nat) (t : Thread) (m : σ) (a : α) (b : β) :
    (run ops p h₁ n t m a).forget = (run ops p h₂ n t m b).forget := by
  induction n generalizing t m a b with
  | zero => rfl
  | succ n ih =>
    have hs := step_hook_irrelevant ops p h₁ h₂ t m a b
    simp only [run]
    revert hs
    cases step ops p h₁ t m a <;> cases step ops p h₂ t m b <;>
      simp only [Out.forget, Prod.mk.injEq, reduceCtorEq, false_and, false_implies]
    · rintro ⟨-, rfl, rfl⟩
      exact ih _ _ _ _
    · rintro ⟨h, rfl, rfl⟩
      simp_all

theorem writeAll_size (r : Array Val) (vs : List (Nat × Val)) : (writeAll r vs).size = r.size := by
  induction vs generalizing r with
  | nil => rfl
  | cons dv vs ih => simp [writeAll, List.foldl] at ih ⊢; rw [ih]; simp

theorem writeAll_other (r : Array Val) (vs : List (Nat × Val)) (d : Nat)
    (h : d ∉ vs.map Prod.fst) : (writeAll r vs)[d]? = r[d]? := by
  induction vs generalizing r with
  | nil => rfl
  | cons dv vs ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at h
    show (writeAll (r.setIfInBounds dv.1 dv.2) vs)[d]? = r[d]?
    rw [ih _ h.2, Array.getElem?_setIfInBounds_ne (Ne.symm h.1)]

theorem writeAll_get (r : Array Val) (vs : List (Nat × Val)) (d : Nat) (v : Val)
    (hnd : (vs.map Prod.fst).Nodup) (hm : (d, v) ∈ vs) (hd : d < r.size) :
    (writeAll r vs)[d]? = some v := by
  induction vs generalizing r with
  | nil => simp at hm
  | cons dv vs ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    show (writeAll (r.setIfInBounds dv.1 dv.2) vs)[d]? = some v
    rcases List.mem_cons.mp hm with he | hm
    · subst he
      rw [writeAll_other _ _ _ hnd.1, Array.getElem?_setIfInBounds_self_of_lt hd]
    · exact ih _ hnd.2 hm (by simpa using hd)

theorem applyMoves_eq (regs : Array Val) (ms : List (Nat × Opnd)) :
    applyMoves regs ms = writeAll regs (ms.map fun ds => (ds.1, fetch regs ds.2)) := by
  match ms with
  | [] => rfl
  | [_] => rfl
  | [_, _] => rfl
  | _ :: _ :: _ :: _ => rfl

/-- Phi moves are parallel: with distinct destinations, each destination receives the value its
source had *before* the edge, whatever the order of the phis. -/
theorem applyMoves_get (regs : Array Val) (ms : List (Nat × Opnd)) (d : Nat) (s : Opnd)
    (hnd : (ms.map Prod.fst).Nodup) (hm : (d, s) ∈ ms) (hd : d < regs.size) :
    (applyMoves regs ms)[d]? = some (fetch regs s) := by
  rw [applyMoves_eq]
  apply writeAll_get _ _ _ _ _ _ hd
  · simpa [List.map_map, Function.comp_def] using hnd
  · exact List.mem_map.mpr ⟨(d, s), hm, rfl⟩

/-- Registers that are no phi destination keep their value. -/
theorem applyMoves_other (regs : Array Val) (ms : List (Nat × Opnd)) (d : Nat)
    (h : d ∉ ms.map Prod.fst) : (applyMoves regs ms)[d]? = regs[d]? := by
  rw [applyMoves_eq]
  apply writeAll_other
  simpa [List.map_map, Function.comp_def] using h

/-- `%a = phi [%b, ...]; %b = phi [%a, ...]` swaps `a` and `b` (sequential assignment would
copy one into the other). -/
theorem phi_swap (x a b : Val) :
    applyMoves #[x, a, b] [(1, .reg 2), (2, .reg 1)] = #[x, b, a] := rfl

end AIRLean.Sem.Eval
