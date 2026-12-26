import AIRLean.Sem.Eval
import AIRLean.Sem.Group
import AIRLean.Sem.MemDefs

/-!
# The evaluator under the threadgroup scheduler

Adapts `AIRLean.Sem.Eval` threads to `AIRLean.Sem.Group`'s `Yield`. A thread (`Th`) is the
evaluator's thread and its thread-private memory `pm` (allocas: the evaluator's memory state,
`Ops P`). Its request (`next`) runs the evaluator, with `Prog.yieldShared`, up to its next event
and turns the event into the scheduler request:
* a load or store of shared memory (address space 1 device, 2 constant, 3 threadgroup) is
  `Yield.load`/`store` of the bytes `Codec` gives (`size`, `enc`, `dec`, as
  `Layout.encode`/`decode`); a value the codec refuses stops the thread with its fault. A value
  with poison bytes is stored with its byte states (`stateLoc`: the same location in address
  space `space + 4`), to threadgroup memory only (to device memory it is `Fault.poisonUse`, as
  `Machine.store_value` reports it); a load whose answer has an uninitialised byte is recorded
  (`Th.uninit`, as the interpreter's uninitialised-read check);
* `llvm.memcpy`/`memmove` (a load, then a store; one side may be private, read or written with
  `Ops.load`/`store` at type `[n x i8]`; byte states are copied) and `llvm.memset` (a store) of
  shared memory; `air.simdgroup_matrix_8x8_load`/`store` on shared memory (one load or store
  per element, `Combine.matOffsets`);
  `llvm.lifetime.*` does nothing here; a call of any other declared function with a shared
  pointer argument is `Fault.unsupported` (its accesses would be missing from the table);
* a barrier, collective, atomic or fence is the scheduler request of that kind, and its
  continuation calls `Eval.resume` with the result.
So every shared access is one scheduler move and one row of its table, the thread never touches
the scheduler memory `M` itself, and the theorems of `GroupSpec` cover evaluator threads
(`eval_loop_run`, `eval_sched_indep`).

Decisions (machine.py in parentheses):
* call sites are the instruction line (site `(function, line)`), priorities the evaluator's
  `(reverse post-order, line)` key (`Eval.prioOf`, as `blk.fn.rpo`);
* `air.simdgroup.barrier` is a collective with no result (`_collective(..., _coll_noop, "sgbar")`);
* collectives are decoded from the callee name as `intrinsics._collective_impl` parses it;
  `shuffle_and_fill_*` take the fill operand as constant when the program's argument is one
  (`const_fill`);
* a result read from an inactive lane, and an approximate (float) reduction, are recorded per
  thread (`Th.inactive`, `Th.approx`: collective lines; `runGrid`'s `keep` collects them), the
  evaluator gets the value (`Bad("inactive")` is a shadow mark on the value);
* atomics on integers of 8, 16, 32 or 64 bits in shared memory: LLVM `atomicrmw` and
  `cmpxchg`, and `air.atomic.<space>.<op>[.weak|.strong][.s|.u].i<w>` with `op` `load store
  xchg add sub and or xor min max cmpxchg` (`_air_atomic`); `cmpxchg` reads the expected value
  through its pointer (shared or private), and on failure writes the old value back there.
  Float atomics (`rmwF`): `atomicrmw xchg fadd fsub` and `air.atomic.*.{load store xchg add sub
  min max}.f<w>`, and `air.atomic.*.cmpxchg.*.f<w>` with its expected value in thread memory
  (`casFY`: bits compared; unsupported where the interpreter's float comparison may differ);
  `atomicrmw fmax`/`fmin` and LLVM float `cmpxchg` are unsupported, as are atomics on private
  memory. An atomic that may write reports an access fault as a write
  (`atomicFault`: the scheduler reads the location first). Orderings: Metal's
  `0 2 3 4 5` are relaxed, acquire, release, acq_rel, seq_cst; an unknown or non-constant one is
  acq_rel (`_SEM_UNKNOWN`); LLVM atomics and fences have scope 3, flags 3 (`_llvm_sem`).
-/

namespace AIRLean.Sem.GroupEval
open AIRLean.IR AIRLean.Sem AIRLean.Sem.Group AIRLean.Sem.Eval

/-- Shared-memory values as bytes. The bytes of `n` memory bytes are the `n` data bytes, or
the data bytes followed by `n` byte states (`Sem.Mem`'s codes) when a state matters: `enc`
gives them for a value with a poison byte, and a load's answer holds them when a byte read is
not initialised (`dec` reads them; `uninit n bs`: a byte of the answer `bs` of an `n`-byte load
is uninitialised). `ftz`: the module flushes fp32 denormals (float collectives). -/
structure Codec where
  size : Ty → Nat
  enc : Ty → Val → R ByteArray
  dec : Ty → ByteArray → R Val
  uninit : Nat → ByteArray → Bool := fun _ _ => false
  ftz : Bool := false
  /-- The size of shared allocation `a`, if known: an access at a negative offset of it is out
  of bounds (`Mem.access`, `Machine.check_access`); unknown, the access is not modelled. -/
  allocSize : Nat → Option Nat := fun _ => none
  /-- Shared allocations a pointer of address space 0 reaches (`Prog.sharedAlloc`). -/
  generic : Nat → Bool := fun _ => false
  /-- The true runtime address space of shared allocation `a` (preserving provenance across
  generic `addrspace(0)`/`addrspace(4)` pointers). -/
  allocSpace : Nat → Option AddrSpace := fun _ => none

/-- Where a thread stands between scheduler moves. -/
inductive Stage where
  /-- Run the evaluator. -/
  | run
  /-- An `air.atomic` compare-exchange of `w`-bit integers at `l` whose expected value `exp`
  was read through `expAt`. -/
  | cas (l : Loc) (w : Nat) (exp new : ByteArray) (expAt : Val) (ord : IR.Ordering) (scope : Nat)
      (line : Nat)
  /-- It failed: write `old` to the shared `expAt`, then answer `old`. -/
  | back (expAt : Loc) (old : ByteArray) (w : Nat) (line : Nat)
  /-- A float `air.atomic` compare-exchange at `l` whose expected value `exp` was read through
  shared `expAt`. -/
  | casF (l : Loc) (k : FKind) (exp new : ByteArray) (expAt : Val) (ord : IR.Ordering) (scope : Nat)
      (line : Nat)
  /-- Float CAS failed: write `old` to the shared `expAt`, then answer `old`. -/
  | backF (expAt : Loc) (old : ByteArray) (k : FKind) (line : Nat)
  /-- Plain stores at `line` still to make (`(location, bytes)`), then answer nothing. -/
  | stores (rest : List (Loc × ByteArray)) (line : Nat)
  /-- Plain stores at `line` still to make, then answer `ret` (for `frexp`/`sincos` with shared out-ptr). -/
  | storesRet (rest : List (Loc × ByteArray)) (line : Nat) (ret : Option Val)
  /-- A `simdgroup_matrix` load at `line` of elements of type `ety` still to read at `rest`,
  the elements read so far `got`, then answer the `n`-element vector. -/
  | mload (ety : Ty) (n line : Nat) (rest : List Loc) (got : Array Val)
  /-- Stopped at a fault found while answering the event at `line`. -/
  | fail (f : Fault) (line : Nat)
  deriving Inhabited

/-- The last poll of a thread (`machine.Thread.spin`): `count` identical polls of `loc` at `line`
that read `val`. -/
structure Poll where
  line : Nat
  loc : Loc
  val : ByteArray
  count : Nat

/-- Identical polls before a thread counts as spinning (`machine.SPIN_READS`). -/
def spinReads : Nat := 64

/-- Steps a spinning thread gets once nothing can release it (`machine.SPIN_BUDGET`). -/
def spinBudget : Nat := 20000

structure Th (P : Type) where
  t : Thread
  /-- Thread-private memory. -/
  pm : P
  stage : Stage := .run
  /-- Lines of collectives whose result read an inactive lane. -/
  inactive : Array Nat := #[]
  /-- Lines of collectives whose result depends on an undef operand. -/
  approx : Array Nat := #[]
  /-- Lines of loads of shared memory that read uninitialised bytes. -/
  uninit : Array Nat := #[]
  /-- The last poll (an atomic read that left memory unchanged). -/
  poll : Option Poll := none
  /-- The last poll made it a spinner: its next request is `Yield.spin`. -/
  spinning : Bool := false
  /-- Polls are not counted any more, and the thread stops after `stepCap` steps
  (`Thread.spin_off`, `spin_budget`). -/
  spinOff : Bool := false
  stepCap : Option Nat := none
  /-- Its atomic request may write: an access fault of it is a write fault (`atomicFault`). -/
  atomicW : Bool := false

instance {P : Type} [Inhabited P] : Inhabited (Th P) := ⟨{ t := default, pm := default }⟩

/-! ## Values and bytes -/

def leBytes (n : Nat) (x : UInt64) : ByteArray :=
  ⟨(Array.range n).map fun i => (x >>> (8 * i).toUInt64).toUInt8⟩

def leWord (b : ByteArray) : UInt64 :=
  (List.range b.size).foldr (fun i acc => (acc <<< 8) ||| b[i]!.toUInt64) 0

/-- The `n` data bytes of a load's answer (`Codec`). -/
def dataOf (n : Nat) (b : ByteArray) : ByteArray := if b.size ≤ n then b else b.extract 0 n

def natArg (v : Option Val) : Option Nat :=
  match v with
  | some (.int _ b) => some b.toNat
  | _ => none

/-- Byte count of a `w`-bit atomic. -/
def atomicBytes (w : Nat) : R Nat :=
  if w = 8 ∨ w = 16 ∨ w = 32 ∨ w = 64 then pure (w / 8)
  else throw (.unsupported s!"atomic on i{w}")

def bits (w : Nat) : Val → R UInt64
  | .int w' b => if w' = w then pure b else throw (.unsupported "atomic operand width")
  | _ => throw (.unsupported "atomic operand not an integer")

def fbits (k : FKind) : Val → R UInt64
  | .flt k' b => if k' == k then pure b else throw (.unsupported "atomic operand format")
  | _ => throw (.unsupported "atomic operand not a float")

/-- The little-endian word of the `n` data bytes of a load's answer. -/
def word (n : Nat) (b : ByteArray) : UInt64 := leWord (dataOf n b)

/-- Is `v` a pointer into shared memory? -/
def isShared : Val → Bool
  | .ptr as _ => as != 0
  | _ => false

/-- The location of a pointer into shared memory. -/
def locOf (v : Val) : R Loc :=
  match v with
  | .ptr as ⟨a, off⟩ =>
    if as = 0 then throw (.unsupported "access of private memory as shared memory")
    else if 3 < as then throw (.unsupported s!"address space {as}")
    else if off ≥ 0 then pure ⟨as, a, off.toNat⟩ else throw (.unsupported "negative offset")
  | _ => throw (.unsupported "shared address")

/-- Metal's memory order argument. -/
def ordOf : Option Nat → IR.Ordering
  | some 0 => .monotonic
  | some 1 | some 2 => .acquire
  | some 3 => .release
  | some 5 => .seq_cst
  | _ => .acq_rel

/-! ## Collectives -/

def redOf : String → Option RedOp
  | "sum" => some .sum | "product" => some .product | "min" => some .min | "max" => some .max
  | "and" => some .and | "or" => some .or | "xor" => some .xor
  | _ => none

/-- The collective `air.simd_<op>[.s|.u]...` or `air.quad_<op>...` with result type `ty`;
`consts[i]`: argument `i` is a constant; `ftz`: the module flushes fp32 denormals. Also
`air.simdgroup_matrix_8x8_multiply_accumulate` (`intrinsics._simdgroup_matrix`). -/
def collOf (name : String) (ty : Ty) (consts : Array Bool) (ftz : Bool) : R Coll := do
  -- the multiply-accumulate (every `simdgroup_matrix` step) without splitting its name
  let mma := "air.simdgroup_matrix_8x8_multiply_accumulate"
  if name == mma || name.startsWith (mma ++ ".") then
    match ty with
    | .vec _ (.float k) => return { kind := .mma k, ftz }
    | _ => throw (.unsupported s!"{name}: result type")
  let parts := name.splitOn "."
  let fam := parts[1]?.getD ""
  if fam == "simdgroup_matrix_8x8_multiply_accumulate" then
    match ty with
    | .vec _ (.float k) => return { kind := .mma k, ftz }
    | _ => throw (.unsupported s!"{name}: result type")
  let quad := fam.startsWith "quad_"
  unless quad || fam.startsWith "simd_" do throw (.unsupported s!"collective {name}")
  let op := (fam.drop 5).toString
  let signed := parts[2]? == some "s"
  let width : R Nat := match ty with
    | .int w => pure w
    | _ => throw (.unsupported s!"{name}: result type")
  let kind ← match op with
    | "any" => pure .any
    | "all" => pure .all
    | "ballot" => return { kind := .ballot (← width), quad, ftz }
    | "active_threads_mask" => return { kind := .activeMask (← width), quad, ftz }
    | "is_first" => pure .isFirst
    | "shuffle" => pure .shuffle
    | "broadcast" => pure .broadcast
    | "shuffle_down" => pure .shuffleDown
    | "shuffle_up" => pure .shuffleUp
    | "shuffle_xor" => pure .shuffleXor
    | "shuffle_rotate_down" => pure .rotateDown
    | "shuffle_rotate_up" => pure .rotateUp
    | "broadcast_first" => pure .broadcastFirst
    | "shuffle_and_fill_up" => pure (.fillUp (consts.getD 1 false))
    | "shuffle_and_fill_down" => pure (.fillDown (consts.getD 1 false))
    | _ =>
      match redOf op with
      | some r => pure (.reduce r signed)
      | none =>
        let incl := op.startsWith "prefix_inclusive_"
        if incl || op.startsWith "prefix_exclusive_" then
          match redOf (op.drop 17).toString with
          | some r => pure (.scan r signed incl)
          | none => throw (.unsupported s!"collective {name}")
        else throw (.unsupported s!"collective {name}")
  pure { kind, quad, ftz }

/-! ## Atomics -/

/-- `intrinsics._RMW` on `w`-bit patterns. -/
def rmw (op : RmwOp) (w : Nat) (o v : UInt64) : R UInt64 :=
  let m := mask w
  let sb : UInt64 := (1 : UInt64) <<< (w - 1).toUInt64
  let sle (a b : UInt64) := (a ^^^ sb) ≤ (b ^^^ sb)
  match op with
  | .xchg => pure v
  | .add => pure ((o + v) &&& m)
  | .sub => pure ((o - v) &&& m)
  | .and => pure (o &&& v)
  | .nand => pure ((~~~(o &&& v)) &&& m)
  | .or => pure (o ||| v)
  | .xor => pure (o ^^^ v)
  | .max => pure (if sle v o then o else v)
  | .min => pure (if sle o v then o else v)
  | .umax => pure (if v ≤ o then o else v)
  | .umin => pure (if o ≤ v then o else v)
  | .fadd | .fsub | .fmax | .fmin => throw (.unsupported "float atomic on integers")

/-- Float atomics on format `k` as the interpreter computes them: `fadd`/`fsub` are the
arithmetic add/sub, with FTZ on binary32 in either math mode (`intrinsics._float_add`, MEASURED);
`fmax`/`fmin` are IEEE maxNum/minNum (`fp._fmax`, `_fmin`: NaN loses, `+0 > -0`, the operand
returned as it is); `xchg` stores `v`. -/
def rmwF (op : RmwOp) (k : FKind) (o v : UInt64) : R UInt64 :=
  match op with
  | .xchg => pure v
  | .fadd => pure (Float.binop .add k (k == .float) o v).bits
  | .fsub => pure (Float.binop .sub k (k == .float) o v).bits
  | .fmax | .fmin =>
    let isMax := op == .fmax
    if Float.isNaN k o then pure v else if Float.isNaN k v then pure o
    else if Float.isZero k o && Float.isZero k v then
      pure (if Float.neg k o == isMax then v else o)
    else
      let x := Float.key k o
      let y := Float.key k v
      pure (if (if isMax then y < x else x < y) then o else v)
  | _ => throw (.unsupported s!"float atomic {repr op}")

/-- The float atomic of an AIR name's operation (`add sub min max xchg`). -/
def airRmwF : String → Option RmwOp
  | "add" => some .fadd | "sub" => some .fsub | "min" => some .fmin | "max" => some .fmax
  | "xchg" => some .xchg
  | _ => none

/-- The float format of an AIR type suffix. -/
def fkindOf : String → Option FKind
  | "f32" => some .float | "f16" => some .half | "bf16" => some .bfloat | "f64" => some .double
  | _ => none

/-- Parse a vector AIR atomic type suffix such as `v2f16`, `v4f16`, `v2bf16`, `v2f32`, `v2i32`:
returns `(lanes, elementType)` when total byte size is at most 16. -/
def vecAtomicTy? (s : String) : Option (Nat × Ty) := do
  if !s.startsWith "v" then none
  let rest := (s.drop 1).toString
  let digits := (rest.takeWhile Char.isDigit).toString
  let n ← digits.toNat?
  if n < 2 then none
  let tail := (rest.drop digits.length).toString
  if let some k := fkindOf tail then
    if n * (k.bits / 8) ≤ 16 then some (n, .float k) else none
  else if tail.startsWith "i" then
    let w ← (tail.drop 1).toString.toNat?
    if (w == 8 || w == 16 || w == 32 || w == 64) && n * (w / 8) ≤ 16 then some (n, .int w) else none
  else none

def airRmw (op : String) (signed : Bool) : Option RmwOp :=
  match op with
  | "xchg" => some .xchg | "add" => some .add | "sub" => some .sub | "and" => some .and
  | "or" => some .or | "xor" => some .xor
  | "min" => some (if signed then .min else .umin)
  | "max" => some (if signed then .max else .umax)
  | _ => none

/-- Is `name` an MSL 3.2 coherent load (`air.load.{system,device}_coherent.*`)? -/
def isCoherentLoad (name : String) : Bool :=
  name.startsWith "air.load.system_coherent." || name.startsWith "air.load.device_coherent."

/-- Is `name` an MSL 3.2 coherent store (`air.store.{system,device}_coherent.*`)? -/
def isCoherentStore (name : String) : Bool :=
  name.startsWith "air.store.system_coherent." || name.startsWith "air.store.device_coherent."

/-- Synchronization scope of an MSL 3.2 coherent load/store (`2` = device, `3` = system). -/
def coherentScope (name : String) : Nat :=
  if name.startsWith "air.load.system_coherent." || name.startsWith "air.store.system_coherent." then 3
  else 2

/-- Recover the IR type of a scalar or vector runtime value (for coherent stores). -/
def valTyOf : Val → Option Ty
  | .int w _ => some (.int w)
  | .flt k _ => some (.float k)
  | .vec es => do
    let e ← es[0]?
    let et ← match e with
      | .int w _ => some (.int w)
      | .flt k _ => some (.float k)
      | .poison t | .undef t => some t
      | _ => none
    pure (.vec es.size et)
  | .poison t | .undef t => some t
  | _ => none

/-- May atomic event `e` write? -/
def atomicWrites (e : ThreadEvent) : Bool :=
  match e with
  | .atomic (.air name) .. =>
    if isCoherentLoad name then false
    else if isCoherentStore name then true
    else (name.splitOn ".")[3]? != some "load"
  | .atomic .. => true
  | _ => false

/-- The scheduler reads an atomic's location before it writes it (`Group.act`), so the access
fault of an atomic that may write comes as a read fault; the interpreter checks such an atomic
as a write (`Machine.atomic_access`). The fault `f` of event `e` as the interpreter reports it. -/
def atomicFault (e : ThreadEvent) (f : Fault) : Fault :=
  if !atomicWrites e then f else asWrite f
where
  asWrite : Fault → Fault
    | .oob a o n s _ => .oob a o n s true
    | .nullDeref _ => .nullDeref true
    | .dead a _ => .dead a true
    | f => f

/-- `atomicFault` for an access fault of request `y` (`Group.act`; the thread state tells whether
its atomic may write). -/
def faultAt {P M : Type} (y : Yield (Th P) M) (f : Fault) : Fault :=
  match y with
  | .atomic _ _ _ _ _ _ th _ => if th.atomicW then atomicFault.asWrite f else f
  | _ => f

/-! ## Threads -/

section
variable {P M : Type} (ops : Ops P) (p : Prog) (cd : Codec)

def noHook : Hook Unit := fun _ _ _ _ => ()

/-- Continue after the scheduler's answer. -/
def resumed (th : Th P) (v : Option Val) : Th P := { th with t := resume th.t v, stage := .run }

def failed (th : Th P) (f : Fault) (line : Nat) : Th P := { th with stage := .fail f line }

/-- Record that the `n`-byte load at `line` answered `bs` (an uninitialised read). -/
def got (th : Th P) (line n : Nat) (bs : ByteArray) : Th P :=
  if cd.uninit n bs then { th with uninit := th.uninit.push line } else th

/-- Continue with the value of type `ty` the load at `line` read (`bs`). -/
def answer (th : Th P) (ty : Ty) (line : Nat) (bs : ByteArray) : Th P :=
  let th := got cd th line (cd.size ty) bs
  match cd.dec ty bs with
  | .ok v => resumed th (some v)
  | .error f => failed th f line

/-- Where the byte states of the bytes at `l` are written (`Codec`): address space
`l.space + 4`, which no pointer has. -/
def stateLoc (l : Loc) : Loc := { l with space := l.space + 4 }

/-- The plain stores that write the bytes `bs` of `n` memory bytes (`Codec`) to `l`: the data,
then the byte states if `bs` holds them. -/
def storesOf (l : Loc) (n : Nat) (bs : ByteArray) : List (Loc × ByteArray) :=
  if n < bs.size then [(l, bs.extract 0 n), (stateLoc l, bs.extract n bs.size)] else [(l, bs)]

/-- `storesOf` for a store of a value: one with a poison byte cannot go to device or constant
memory (the interpreter reports it there, `Machine.store_value`); threadgroup memory keeps it. -/
def storeOf (l : Loc) (n : Nat) (bs : ByteArray) : R (List (Loc × ByteArray)) :=
  if n < bs.size && l.space != 3 then throw (.poisonUse "a value stored to device memory")
  else pure (storesOf l n bs)

/-- Make the stores `ss` of the instruction at `line`, then continue with `th` answered
nothing. -/
def storesY (th : Th P) (line : Nat) : List (Loc × ByteArray) → Yield (Th P) M ⊕ Th P
  | [] => .inr (resumed th none)
  | [(l, bs)] => .inl (.store l bs line (resumed th none))
  | (l, bs) :: rest => .inl (.store l bs line { th with stage := .stores rest line })

/-- Make the stores `ss` of the instruction at `line`, then continue with `th` answered `ret`. -/
def storesYRet (th : Th P) (line : Nat) (ret : Option Val) : List (Loc × ByteArray) → Yield (Th P) M ⊕ Th P
  | [] => .inr (resumed th ret)
  | [(l, bs)] => .inl (.store l bs line (resumed th ret))
  | (l, bs) :: rest => .inl (.store l bs line { th with stage := .storesRet rest line ret })

/-- `p` moved by `d` bytes. -/
def offsetPtr (p : Val) (d : Int) : Val :=
  match p with
  | .ptr as q => .ptr as ⟨q.alloc, q.off + d⟩
  | v => v

def withOut (th : Th P) (line : Nat) (o : Out) : Th P :=
  { th with inactive := if o.inactive then th.inactive.push line else th.inactive,
            approx := if o.approx then th.approx.push line else th.approx }

/-- `n` bytes as a value of type `[n x i8]` (private memory's side of a copy). -/
def bytesTy (n : Nat) : Ty := .arr n (.int 8)

/-- A pointer into shared memory: of address space 1 to 3, or of address space 0/4 into a shared
allocation (a global declared in address space 0, or a shared pointer loaded through a generic
pointer type). -/
def sharedPtr (v : Val) : Bool :=
  match v with
  | .ptr as q =>
    if cd.generic q.alloc || (cd.allocSpace q.alloc).isSome then true else as != 0 && as != 4
  | _ => false

/-- `locOf` for an `n`-byte access (`w`: a write) through `p`: resolves generic (`0`/`4`) pointers
to their allocation's true runtime space via `cd.allocSpace`, and at a negative offset of an
allocation of known size raises the out-of-bounds fault `Mem.access` gives. Only within the
interpreter's window of an allocation (`runopts.PTR_CENTER`: an offset of `-2^39` or below makes a
wild pointer there, reported as a null access). -/
def locAt (p : Val) (n : Nat) (w : Bool) : R Loc :=
  match p with
  | .ptr as ⟨a, off⟩ =>
    let sp := if as == 0 || 3 < as then (cd.allocSpace a).getD as else as
    if off < 0 && -(2 ^ 39 : Int) < off && (0 < sp || sharedPtr cd p) && sp ≤ 3 && a ≠ 0 then
      match cd.allocSize a with
      | some s => throw (.oob a off n s w)
      | none => locOf (.ptr sp ⟨a, off⟩)
    else if sp == 0 && sharedPtr cd p && 0 ≤ off then pure ⟨0, a, off.toNat⟩
    else locOf (.ptr sp ⟨a, off⟩)
  | _ => locOf p

/-- A failed compare-exchange writes the value it found to the expected value's place. -/
def writeBack (th : Th P) (expAt : Val) (old : ByteArray) (w : Nat) (line : Nat) : Th P :=
  if sharedPtr cd expAt then
    match locAt cd expAt (w / 8) true with
    | .ok l => { th with stage := .back l old w line }
    | .error f => failed th f line
  else
    match ops.store th.pm (.int w) (.int w (leWord old)) expAt none with
    | .ok pm => resumed { th with pm } (some (.int w (leWord old)))
    | .error f => failed th f line

/-- The compare-exchange of the `w`-bit `exp` by `new` at `l`, the expected value read through
`expAt`. -/
def casY (th : Th P) (l : Loc) (w : Nat) (exp new : ByteArray) (expAt : Val) (ord : IR.Ordering)
    (sc line : Nat) : Yield (Th P) M :=
  let same (old : ByteArray) := (dataOf (w / 8) old).data == (dataOf (w / 8) exp).data
  .atomic l (w / 8) (fun old => if same old then some new else none) ord sc line th
    fun th old => if same old then resumed th (some (.int w (word (w / 8) old)))
      else writeBack ops cd th expAt (dataOf (w / 8) old) w line

/-- A failed float compare-exchange writes the value it found to the expected value's place. -/
def writeBackF (th : Th P) (expAt : Val) (old : ByteArray) (k : FKind) (line : Nat) : Th P :=
  if sharedPtr cd expAt then
    match locAt cd expAt (k.bits / 8) true with
    | .ok l => { th with stage := .backF l old k line }
    | .error f => failed th f line
  else
    let o := leWord old
    match ops.store th.pm (.float k) (.flt k o) expAt none with
    | .ok pm => resumed { th with pm } (some (.flt k o))
    | .error f => failed th f line

/-- A float compare-exchange (`air.atomic.*.cmpxchg.*.f<w>`) whose expected value `e` was read
from private or shared memory at `expAt`: it writes `nv` when the old value's bits equal `e`
(bitwise comparison, MEASURED on M4 Pro `eval/research/probes/atomics.py` `float_cmpxchg`: `+0` != `-0`,
identical NaN bit patterns match, distinct NaN payloads fail, denormals are not flushed); on
failure the old value is written back to `expAt`. -/
def casFY (th : Th P) (k : FKind) (l : Loc) (e nv : UInt64) (expAt : Val) (ord : IR.Ordering)
    (sc line : Nat) : Yield (Th P) M :=
  let n := k.bits / 8
  .atomic l n (fun old => if word n old == e then some (leBytes n nv) else none) ord sc line th
    fun th old =>
      let o := word n old
      if o == e then resumed th (some (.flt k o))
      else writeBackF ops cd th expAt (dataOf n old) k line

/-- Count a poll of `l` at `line` that read `old` (`machine.note_poll`): an atomic that is not a
plain store and left the bytes as they were. -/
def polled (th : Th P) (l : Loc) (old : ByteArray) (line : Nat) : Th P :=
  if th.spinOff then th else
  match th.poll with
  | some r =>
    if r.line == line && r.loc == l && r.val.data == old.data then
      if r.count + 1 ≥ spinReads then { th with poll := some { r with count := 0 }, spinning := true }
      else { th with poll := some { r with count := r.count + 1 } }
    else { th with poll := some ⟨line, l, old, 1⟩ }
  | none => { th with poll := some ⟨line, l, old, 1⟩ }

/-- An atomic request that counts its polls. -/
def pollY : Yield (Th P) M → Yield (Th P) M
  | .atomic l n upd ord sc line th k =>
    .atomic l n upd ord sc line th fun th old =>
      let same := match upd old with
        | none => true
        | some nw => nw.data == old.data
      k (if same then polled th l old line else th) old
  | y => y

/-- The request for atomic event `(op, ty, ptr, vals)`. -/
def atomicY (th : Th P) (op : AtomicOp) (ty : Ty) (ptr : Val) (vals : Array Val) (line : Nat) :
    R (Yield (Th P) M) := do
  let locN (n : Nat) (w : Bool) : R Loc := locAt cd ptr n w
  match op with
  | .rmw o ord =>
    if let .float k := ty then
      let n ← atomicBytes k.bits
      let l ← locN n true
      let v ← fbits k (vals[0]?.getD default)
      discard <| rmwF o k 0 v
      return (.atomic l n (fun old => (rmwF o k (word n old) v).toOption.map (leBytes n)) ord 3
        line th fun th old => resumed th (some (.flt k (word n old))))
    let .int w := ty | throw (.unsupported "atomicrmw type")
    let n ← atomicBytes w
    let l ← locN n true
    let v ← bits w (vals[0]?.getD default)
    discard <| rmw o w 0 v
    pure (.atomic l n (fun old => (rmw o w (word n old) v).toOption.map (leBytes n)) ord 3
      line th fun th old => resumed th (some (.int w (word n old))))
  | .cmpxchg succ _ _ =>
    let some cv := vals[0]? | throw (.unsupported "cmpxchg operands")
    match cv with
    | .poison _ => throw (.poisonUse "cmpxchg compare operand")
    | .int w _ =>
      let n ← atomicBytes w
      let l ← locN n true
      let c ← bits w cv
      let nv ← bits w (vals[1]?.getD default)
      pure (.atomic l n (fun old => if word n old == c then some (leBytes n nv) else none) succ 3
        line th fun th old => resumed th (some (.agg #[.int w (word n old),
          .int 1 (if word n old == c then 1 else 0)])))
    | .flt k _ =>
      let n ← atomicBytes k.bits
      let l ← locN n true
      let c ← fbits k cv
      let nv ← fbits k (vals[1]?.getD default)
      pure (.atomic l n (fun old => if word n old == c then some (leBytes n nv) else none) succ 3
        line th fun th old => resumed th (some (.agg #[.flt k (word n old),
          .int 1 (if word n old == c then 1 else 0)])))
    | _ => throw (.unsupported "cmpxchg operand")
  | .air name =>
    if isCoherentLoad name then
      let n := cd.size ty
      if n == 0 then throw (.unsupported s!"{name}")
      let l ← locN n false
      return (.atomic l n (fun _ => none) .monotonic (coherentScope name) line th fun th old => answer cd th ty line old)
    if isCoherentStore name then
      let v := vals[0]?.getD default
      let some vty := valTyOf v | throw (.unsupported s!"{name}")
      let n := cd.size vty
      if n == 0 then throw (.unsupported s!"{name}")
      let l ← locN n true
      let raw ← cd.enc vty v
      if raw.size != n then throw (.unsupported s!"{name}: poison store")
      return (.atomic l n (fun _ => some raw) .monotonic (coherentScope name) line th fun th _ => resumed th none)
    let parts := name.splitOn "."
    let tyS := parts.getLastD ""
    let op := parts[3]?.getD ""
    let ordAt (i : Nat) := ordOf (natArg vals[i]?)
    let scopeAt (i : Nat) := (natArg vals[i]?).getD 2
    if let some k := fkindOf tyS then
      let n ← atomicBytes k.bits
      let l ← locN n (op != "load")
      match op with
      | "load" => return (.atomic l n (fun _ => none) (ordAt 0) (scopeAt 1) line th
          fun th old => resumed th (some (.flt k (word n old))))
      | "store" =>
        let v ← fbits k (vals[0]?.getD default)
        return (.atomic l n (fun _ => some (leBytes n v)) (ordAt 1) (scopeAt 2) line th
          fun th _ => resumed th none)
      | "cmpxchg" =>
        let expAt := vals[0]?.getD default
        let nv ← fbits k (vals[1]?.getD default)
        if sharedPtr cd expAt then
          return (.load (← locAt cd expAt n false) n line th fun th exp =>
            let th := GroupEval.got cd th line n exp
            { th with stage := .casF l k exp (leBytes n nv) expAt (ordAt 2) (scopeAt 4) line })
        else
          let e ← fbits k (← ops.load th.pm (.float k) expAt none)
          return casFY ops cd th k l e nv expAt (ordAt 2) (scopeAt 4) line
      | _ =>
        let some o := airRmwF op | throw (.unsupported s!"{name}")
        let v ← fbits k (vals[0]?.getD default)
        return (.atomic l n (fun old => (rmwF o k (word n old) v).toOption.map (leBytes n))
          (ordAt 1) (scopeAt 2) line th fun th old =>
            resumed th (if ty matches .void then none else some (.flt k (word n old))))
    if let some (vn, ety) := vecAtomicTy? tyS then
      let eb := match ety with | .float k => k.bits / 8 | .int w => w / 8 | _ => 0
      let n := vn * eb
      let l ← locN n (op != "load")
      let decVec (old : ByteArray) : Val :=
        .vec ((Array.range vn).map fun i =>
          let lane := leWord (old.extract (i * eb) ((i + 1) * eb))
          match ety with | .float k => .flt k lane | .int w => .int w lane | _ => .undef ety)
      let encVec (es : Array UInt64) : ByteArray :=
        es.foldl (fun acc x => acc ++ leBytes eb x) ByteArray.empty
      let signed := (parts.drop 4).dropLast.contains "s"
      match op with
      | "load" => return (.atomic l n (fun _ => none) (ordAt 0) (scopeAt 1) line th
          fun th old => resumed th (some (decVec (dataOf n old))))
      | "store" =>
        let .vec xs := vals[0]?.getD default | throw (.unsupported s!"{name}: vector operand")
        if xs.size != vn then throw (.unsupported s!"{name}: vector length")
        let bs ← xs.mapM fun x => match ety with | .float k => fbits k x | .int w => bits w x | _ => throw (.unsupported s!"{name}")
        return (.atomic l n (fun _ => some (encVec bs)) (ordAt 1) (scopeAt 2) line th
          fun th _ => resumed th none)
      | _ =>
        let .vec xs := vals[0]?.getD default | throw (.unsupported s!"{name}: vector operand")
        if xs.size != vn then throw (.unsupported s!"{name}: vector length")
        let bs ← xs.mapM fun x => match ety with | .float k => fbits k x | .int w => bits w x | _ => throw (.unsupported s!"{name}")
        let updLane (o v : UInt64) : Option UInt64 := match ety with
          | .float k => (airRmwF op).bind fun ro => (rmwF ro k o v).toOption
          | .int w => (airRmw op signed).bind fun ro => (rmw ro w o v).toOption
          | _ => none
        -- validate op before emitting scheduler request
        if (updLane 0 0).isNone then throw (.unsupported s!"{name}")
        return (.atomic l n (fun old =>
            let d := dataOf n old
            let lanes := (Array.range vn).mapM fun i =>
              updLane (leWord (d.extract (i * eb) ((i + 1) * eb))) bs[i]!
            lanes.map encVec)
          (ordAt 1) (scopeAt 2) line th fun th old =>
            resumed th (if ty matches .void then none else some (decVec (dataOf n old))))
    unless tyS.startsWith "i" do throw (.unsupported s!"{name}")
    let some w := (tyS.drop 1).toString.toNat? | throw (.unsupported s!"{name}")
    let n ← atomicBytes w
    let l ← locN n (op != "load")
    let signed := (parts.drop 4).dropLast.contains "s"
    match op with
    | "load" => pure (.atomic l n (fun _ => none) (ordAt 0) (scopeAt 1) line th
        fun th old => resumed th (some (.int w (word n old))))
    | "store" =>
      let v ← bits w (vals[0]?.getD default)
      pure (.atomic l n (fun _ => some (leBytes n v)) (ordAt 1) (scopeAt 2) line th
        fun th _ => resumed th none)
    | "cmpxchg" =>
      let expAt := vals[0]?.getD default
      let nv ← bits w (vals[1]?.getD default)
      if sharedPtr cd expAt then
        pure (.load (← locAt cd expAt n false) n line th fun th exp =>
          let th := GroupEval.got cd th line n exp
          { th with stage := .cas l w exp (leBytes n nv) expAt (ordAt 2) (scopeAt 4) line })
      else
        -- a private expected value is read now: the scheduler sees only the atomic
        let e ← bits w (← ops.load th.pm (.int w) expAt none)
        pure (casY ops cd th l w (leBytes n e) (leBytes n nv) expAt (ordAt 2) (scopeAt 4) line)
    | _ =>
      let some o := airRmw op signed | throw (.unsupported s!"{name}")
      let v ← bits w (vals[0]?.getD default)
      pure (.atomic l n (fun old => (rmw o w (word n old) v).toOption.map (leBytes n))
        (ordAt 1) (scopeAt 2) line th fun th old =>
          resumed th (if ty matches .void then none else some (.int w (word n old))))

/-- `air.frexp.f*(x, i32* e)` on one scalar: the mantissa in `[0.5, 1)` and the exponent. -/
def frexpScalar (k : FKind) (x : UInt64) : UInt64 × UInt64 :=
  if Float.isNaN k x || Float.isInf k x || Float.isZero k x then (x, 0) else
  let m := Float.mant k x
  let t : Int := m.log2.toNat + 1
  let e := Float.expo k x + t
  (Float.roundE k (Float.neg k x) m (-t) false, Float.intBits 32 e)

/-- `air.frexp` / `___metal_frexp_*` on scalar or vector float `x`: returns `(mantissa, expTy, expVal)`. -/
def frexpVal (name : String) (rty : Ty) (x : Val) : R (Val × Ty × Val) :=
  match rty, x with
  | .float k, .flt k' b =>
    if k != k' then throw (.unsupported name) else
    let (mv, e) := frexpScalar k b
    pure (.flt k mv, .int 32, .int 32 e)
  | .vec n (.float k), .vec xs =>
    if xs.size != n then throw (.unsupported s!"{name}: operands") else do
    let pairs ← xs.mapM fun
      | .flt k' b => if k == k' then pure (frexpScalar k b) else throw (.unsupported name)
      | _ => throw (.unsupported s!"{name}: operands")
    pure (.vec (pairs.map fun (mv, _) => .flt k mv), .vec n (.int 32), .vec (pairs.map fun (_, e) => .int 32 e))
  | _, _ => throw (.unsupported s!"{name}: operands")

/-- `air.sincos` / `fast_sincos` / `precise_sincos` on scalar or vector float `x`: returns `(sinVal, cosTy, cosVal)`. -/
def sincosVal (ftz : Bool) (name : String) (rty : Ty) (x : Val) : R (Val × Ty × Val) :=
  let one (k : FKind) (b : UInt64) : R (Val × Val) := do
    let some rs := Float.airFloat "sin" k ftz #[b] | throw (.unsupported name)
    let some rc := Float.airFloat "cos" k ftz #[b] | throw (.unsupported name)
    pure (.flt k rs.bits, .flt k rc.bits)
  match rty, x with
  | .float k, .flt k' b =>
    if k != k' then throw (.unsupported name) else do
    let (s, c) ← one k b
    pure (s, .float k, c)
  | .vec n (.float k), .vec xs =>
    if xs.size != n then throw (.unsupported s!"{name}: operands") else do
    let pairs ← xs.mapM fun
      | .flt k' b => if k == k' then one k b else throw (.unsupported name)
      | _ => throw (.unsupported s!"{name}: operands")
    pure (.vec (pairs.map (·.1)), .vec n (.float k), .vec (pairs.map (·.2)))
  | _, _ => throw (.unsupported s!"{name}: operands")

/-- A call at `line` of `name` with result type `ty` and a shared pointer among `args`: its
request, or the thread answered at once (`.inr`). `simdgroup_matrix_8x8_load`/`_store` access
the lane's two elements one after the other (`Machine.load_slow`, `store_slow`). -/
def callY (th : Th P) (name : String) (ty : Ty) (args : Array Val) (line : Nat) :
    R (Yield (Th P) M ⊕ Th P) := do
  let pre (s : String) := name.startsWith s
  if pre "llvm.lifetime" then return .inr (resumed th none)
  let lane := th.t.ctx.tidx % SIMD
  if pre "air.simdgroup_matrix_8x8_load" then
    let .vec n ety := ty | throw (.unsupported s!"{name}: result type")
    let p := args[0]?.getD default
    let (d0, d1) ← matOffsets lane (cd.size ety) (args.extract 1 args.size)
    let ls ← [d0, d1].mapM fun d => locAt cd (offsetPtr p d) (cd.size ety) false
    return .inr { th with stage := .mload ety n line ls #[] }
  if pre "air.simdgroup_matrix_8x8_store" then
    let .vec es := args[0]?.getD default | throw (.unsupported s!"{name}: value")
    let some ety := es[0]? >>= leafTy | throw (.unsupported s!"{name}: value")
    let p := args[1]?.getD default
    let (d0, d1) ← matOffsets lane (cd.size ety) (args.extract 2 args.size)
    let mut ss := []
    for (d, k) in [(d0, 0), (d1, 1)] do
      ss := ss ++ (← storeOf (← locAt cd (offsetPtr p d) (cd.size ety) true) (cd.size ety)
        (← cd.enc ety (es.getD k default)))
    return storesY th line ss
  if pre "air.frexp" || pre "___metal_frexp_" then
    let (mv, ety, ev) ← frexpVal name ty (args.getD 0 default)
    let l ← locAt cd (args.getD 1 default) (cd.size ety) true
    return storesYRet th line (some mv) (← storeOf l (cd.size ety) (← cd.enc ety ev))
  if pre "air.sincos." || pre "air.fast_sincos." || pre "air.precise_sincos." then
    let (sv, cty, cv) ← sincosVal cd.ftz name ty (args.getD 0 default)
    let l ← locAt cd (args.getD 1 default) (cd.size cty) true
    return storesYRet th line (some sv) (← storeOf l (cd.size cty) (← cd.enc cty cv))
  unless pre "llvm.memcpy" || pre "llvm.memmove" || pre "llvm.memset" do
    throw (.unsupported s!"{name} with a shared pointer")
  let n ← match (args[2]? : Option Val) with
    | some (.int _ b) => pure b.toNat
    | some (.poison _) => throw (.poisonUse "memory intrinsic length")
    | _ => throw (.unsupported s!"{name}: length")
  if n = 0 then return .inr (resumed th none)
  let dst := args[0]?.getD default
  let src := args[1]?.getD default
  if dst matches .poison _ then
    throw (.poisonUse "memory intrinsic pointer")
  -- a copy at a negative offset is not modelled (`locOf`)
  let loc (v : Val) : R Loc := match v with
    | .ptr as ⟨a, off⟩ =>
      let sp := if as == 0 || 3 < as then (cd.allocSpace a).getD as else as
      if sp == 0 && cd.generic a && 0 ≤ off then pure ⟨0, a, off.toNat⟩
      else locOf (.ptr sp ⟨a, off⟩)
    | _ => locOf v
  if pre "llvm.memset" then
    match src with
    | .int 8 c =>
      return .inl (.store (← loc dst) ⟨Array.replicate n c.toUInt8⟩ line (resumed th none))
    | .poison _ =>
      let bs : ByteArray := ⟨Array.replicate n 0⟩ ++ ⟨Array.replicate n stPoison⟩
      return storesY th line (storesOf (← loc dst) n bs)
    | _ => throw (.unsupported s!"{name}: fill byte")
  if src matches .poison _ then
    throw (.poisonUse "memory intrinsic pointer")
  -- a copy copies the byte states too (`Machine.memcpy`)
  match sharedPtr cd dst, sharedPtr cd src with
  | true, true =>
    let ld ← loc dst
    return .inl (.load (← loc src) n line th fun th bs =>
      { th with stage := .stores (storesOf ld n bs) line })
  | true, false =>
    let bs ← cd.enc (bytesTy n) (← ops.load th.pm (bytesTy n) src none)
    return storesY th line (storesOf (← loc dst) n bs)
  | _, _ =>
    return .inl (.load (← loc src) n line th fun th bs =>
      match cd.dec (bytesTy n) bs >>= fun v => ops.store th.pm (bytesTy n) v dst none with
      | .ok pm => resumed { th with pm } none
      | .error f => failed th f line)

/-- Do two `n`-byte shared locations overlap on the same non-null canonical allocation? -/
def memcpyLocOverlap (ld ls : Loc) (n : Nat) : Bool :=
  ld.alloc != 0 && ld.alloc == ls.alloc && n > 0 && ld.off < ls.off + n && ls.off < ld.off + n

/-- Distinguish `llvm.memcpy` from `llvm.memmove` on shared memory, canonicalizing both locations
through `canon` (such as `Replay.aliasLoc`) when present: overlapping `llvm.memcpy` raises
`Fault.poisonUse "overlapping llvm.memcpy"`, while `llvm.memmove`, zero-length copies, and disjoint
ranges return `.ok ()`. -/
def checkMemcpyOverlap (canon : Loc → Nat → Loc) (cd : Codec) (name : String) (args : Array Val) :
    R Unit := do
  if !name.startsWith "llvm.memcpy" then return ()
  let some n := natArg args[2]? | return ()
  if n = 0 then return ()
  let dst := args[0]?.getD default
  let src := args[1]?.getD default
  if !(sharedPtr cd dst && sharedPtr cd src) then return ()
  let loc (v : Val) : Option Loc := match v with
    | .ptr as ⟨a, off⟩ =>
      let sp := if as == 0 || 3 < as then (cd.allocSpace a).getD as else as
      if sp == 0 && cd.generic a && 0 ≤ off then some ⟨0, a, off.toNat⟩
      else (locOf (.ptr sp ⟨a, off⟩)).toOption
    | _ => none
  match loc dst, loc src with
  | some ld, some ls =>
    let cd' := canon ld n
    let cs' := canon ls n
    if memcpyLocOverlap cd' cs' n then throw (.poisonUse "overlapping llvm.memcpy")
    else return ()
  | _, _ => return ()

theorem memcpyLocOverlap_disjoint {ld ls : Loc} {n : Nat}
    (h : ld.alloc ≠ ls.alloc ∨ n = 0 ∨ ld.off + n ≤ ls.off ∨ ls.off + n ≤ ld.off) :
    memcpyLocOverlap ld ls n = false := by
  unfold memcpyLocOverlap
  rcases h with h | h | h | h
  · simp [h]
  · simp [h]
  · simp [show ¬ ls.off < ld.off + n by omega]
  · simp [show ¬ ld.off < ls.off + n by omega]

theorem checkMemcpyOverlap_memmove_ok (canon : Loc → Nat → Loc) (cd : Codec) (name : String)
    (args : Array Val) (h : name.startsWith "llvm.memcpy" = false) :
    checkMemcpyOverlap canon cd name args = .ok () := by
  simp [checkMemcpyOverlap, h, pure, Except.pure]

theorem checkMemcpyOverlap_zero_ok (canon : Loc → Nat → Loc) (cd : Codec) (name : String)
    (args : Array Val) (h : natArg args[2]? = some 0) :
    checkMemcpyOverlap canon cd name args = .ok () := by
  unfold checkMemcpyOverlap
  split
  · rfl
  · simp [h, pure, Except.pure]

/-- The request for event `e` (`.inr`: answered at once, run the evaluator again). -/
def request (th : Th P) (e : ThreadEvent) : Yield (Th P) M ⊕ Th P :=
  let lift (line : Nat) (r : R (Yield (Th P) M)) : Yield (Th P) M ⊕ Th P := match r with
    | .ok y => .inl y
    | .error f => .inl (.fault f line th)
  match e with
  | .load ty ptr _ line =>
    lift line do
      pure (.load (← locAt cd ptr (cd.size ty) false) (cd.size ty) line th fun th => answer cd th ty line)
  | .store ty v ptr _ line =>
    match locAt cd ptr (cd.size ty) true >>= fun l => cd.enc ty v >>= storeOf l (cd.size ty) with
    | .ok ss => storesY th line ss
    | .error f => .inl (.fault f line th)
  | .call name ty args line => match callY ops cd th name ty args line with
    | .ok r => r
    | .error f => .inl (.fault f line th)
  | .barrier false args prio line =>
    .inl (.barrier line prio ((natArg args[0]?).getD 3) (resumed th none))
  | .barrier true _ prio line =>
    .inl (.coll line prio { kind := .sync } #[] th fun th _ => resumed th none)
  | .simd op ty args consts prio line => lift line do
    let c ← collOf op ty consts cd.ftz
    pure (.coll line prio c args th fun th o =>
      withOut (resumed th (if ty == .void then none else some o.val)) line o)
  | .atomic op ty ptr vals line =>
    -- a plain atomic store is not a poll (`atomic_access(store_only=True)`)
    let store := match op with
      | .air name => isCoherentStore name || (name.splitOn ".")[3]? == some "store"
      | _ => false
    let th : Th P := { th with atomicW := atomicWrites e }
    match atomicY ops cd th op ty ptr vals line with
    | .ok y => .inl (if store then y else pollY y)
    | .error f => .inl (.fault (atomicFault e f) line th)
  | .fence (some ord) _ _ => .inl (.fence 3 ord 3 (resumed th none))
  | .fence none args _ =>
    match natArg args[0]?, natArg args[1]?, natArg args[2]? with
    | some fl, some o, some sc => .inl (.fence fl (ordOf (some o)) sc (resumed th none))
    | _, _, _ => .inl (.fence 0 .acq_rel 2 (resumed th none))
  | .done _ => .inl (.done th)
  | .fault f line => .inl (.fault f line th)

/-- The scheduler request of a thread: `cap` bounds the evaluator steps of each thread. The
evaluator runs with `yieldShared` whatever `p` says. -/
def next (cap : Nat) : Th P → Yield (Th P) M :=
  go { p with yieldShared := true } (cap + 1)
where
  /-- At most `k` evaluator runs (each takes a step, so `cap + 1` runs are never short). -/
  go (q : Prog) : Nat → Th P → Yield (Th P) M
    | 0, th => .fault .budget 0 th
    | k + 1, th =>
      if th.spinning then
        match th.poll with
        | some r => .spin r.loc r.val r.line { th with spinning := false }
        | none => .fault (.unsupported "spin without a poll") 0 th
      else
      match th.stage with
      | .run =>
        -- take the thread apart, so that the evaluator updates its registers and private
        -- memory in place
        let ⟨t, pm, st, ina, apx, un, pl, sp, off, sc, aw⟩ := th
        let lim := match sc with
          | some c => min c cap
          | none => cap
        let (e, t, pm, _) := runEvent ops q noHook (lim - t.steps) t pm ()
        match request ops cd ⟨t, pm, st, ina, apx, un, pl, sp, off, sc, aw⟩ e with
        | .inl y => y
        | .inr th' => go q k th'
      | .cas l w exp new expAt ord sc line => pollY (casY ops cd th l w exp new expAt ord sc line)
      | .back expAt old w line => .store expAt old line (resumed th (some (.int w (leWord old))))
      | .casF l k exp new expAt ord sc line => pollY (casFY ops cd th k l (leWord (dataOf (k.bits / 8) exp)) (leWord new) expAt ord sc line)
      | .backF expAt old k line => .store expAt old line (resumed th (some (.flt k (leWord old))))
      | .stores ss line => match storesY th line ss with
        | .inl y => y
        | .inr th' => go q k th'
      | .storesRet ss line ret => match storesYRet th line ret ss with
        | .inl y => y
        | .inr th' => go q k th'
      | .mload ety n line ls got =>
        match ls with
        | l :: rest => .load l (cd.size ety) line th fun th bs =>
          let th := GroupEval.got cd th line (cd.size ety) bs
          match cd.dec ety bs with
          | .ok v => { th with stage := .mload ety n line rest (got.push v) }
          | .error f => failed th f line
        | [] => go q k (resumed th (some (.vec (got ++ Array.replicate (n - got.size) (.undef ety)))))
      | .fail f line => .fault f line th

end

end AIRLean.Sem.GroupEval
