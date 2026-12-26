import AIRLean.Sem.MonitorCore
import AIRLean.Sem.RaceDet
import AIRLean.Sem.Concrete
import AIRLean.Sem.GroupEval
import AIRLean.Sem.CollSh
import AIRLean.Sem.Sparse
import AIRLean.Sem.Tensor
import AIRLean.Sem.Texture
import AIRLean.Sem.Raytracing
import AIRLean.Sem.Render
import AIRLean.Sem.DiffExec
import AIRLean.Sem.WitTrace
import AIRLean.Sem.PerfFacts
import AIRLean.Sem.SpecUlpDefs

/-!
# The evaluator as a stage B finder

The threadgroup scheduler (`Sem.Group`) with evaluator threads (`Sem.GroupEval`) and the taint
monitor (`Sem.Monitor`) on every step, giving the findings `tests/sem_ref/machine.py` reports for
a launch. A thread (`FT`) is an evaluator thread, its register shadows and path taint; byte
shadows of every allocation (`MemShs`, private and shared) live in the run loop and are handed
to the one thread that runs at a time (`fnext`).

**Only DEFINITE, or nothing.** The monitor is at least as tainted as the interpreter
(`docs/lean.md`, "Taint monitor and stage B finder"), so a DEFINITE finding here is DEFINITE
there, while a SUSPECT one may be DEFINITE there. So a run that reaches a SUSPECT finding, or
anything else this module does not decide the way the interpreter does, stops with
`Fault.unsupported` and the caller falls back to the interpreter for the launch: a non-exact
operand of an atomic, a collective left uncomputed (an undef operand), a `simdgroup_matrix`
load or store of thread memory, a NaN stored to memory
(the interpreter makes integer reads of its bytes approximate), a misaligned access, an access
fault in thread memory, poison used where it stops the evaluator, a step budget, a spin-wait,
and a race the detector (`Sem.RaceDet`) does not classify as the interpreter does (a test-and-set
it cannot compare, a race on a compare-exchange's expected value).

**Races.** Every shared access of a tracked allocation goes through `RaceDet.access`
(`Run.access`, `Machine.rec`); a race of a plain load whose value holds no poison-like value
gives that value the race's shadow (`Kind.race`): SUSPECT with `unused_read` until the value
reaches an observable use, DEFINITE there (`Run.add`, `report_bad`). Write/write races of an
interval are classified when it ends (`Run.flush`, `flush_ww`); uses of uninitialised
threadgroup memory wait for the end of the threadgroup and are dropped on a raced word
(`Run.finalize`, `finalize_uninit`).

**What goes on after a finding, as in the interpreter.** An out-of-bounds load of shared memory
gives zero with a tainted shadow and the store is dropped (`Machine.check_access`); a division
by zero gives zero (`INT_MIN` for `sdiv` overflow), tainted; `unreachable` ends the thread.

**Schedule.** `Machine.run_tg`: threads in index order, each until it waits. A thread released
by a barrier or a collective runs nothing until the scheduler picks it (`FT.lazy`, a fence
request with no effect), so the order in which threads run their thread-private code is the
interpreter's, and so are the witnesses of the findings.
-/

namespace AIRLean.Sem.Finder
open AIRLean.IR AIRLean.Sem AIRLean.Sem.Eval AIRLean.Sem.Shadow AIRLean.Sem.Rules
open AIRLean.Sem.Monitor AIRLean.Sem.Group
open AIRLean.Sem.CollSh (comb)

abbrev Th := GroupEval.Th Concrete.Priv

/-- A shared allocation: its size, address space and the offset its MTLBuffer view starts at
(`Alloc.abase`, for alignment). -/
structure AInfo where
  size : Nat
  space : Nat
  abase : Nat := 0
  deriving Inhabited

/-- Where a poison-like value read from memory (uninitialised or stale bytes) was read: the
allocation, offset and size of the load, and for thread memory the line of its `alloca`
(`Bad.loc`, `Bad.addr`). -/
structure Origin where
  alloc : Nat
  off : Int
  bytes : Nat
  allocaLine : Option Nat := none
  /-- The size of that `alloca` (shared allocations: `Cfg.shared`). -/
  allocaSize : Nat := 0
  deriving Inhabited, BEq

/-- A fault in words. -/
def faultText : Fault → String
  | .oob a off n size w => s!"{if w then "write" else "read"} of {n} bytes at {off} of allocation {a} (size {size})"
  | .nullDeref w => s!"{if w then "write" else "read"} through null"
  | .dead a w => s!"{if w then "write" else "read"} of dead allocation {a}"
  | .constWrite a off n => s!"write of {n} bytes to read-only constant allocation {a} at +{off}"
  | .divByZero => "division by zero"
  | .divOverflow => "division overflow"
  | .unreachable => "unreachable"
  | .uninit a off n => s!"uninitialised read of {n} bytes at {off} of allocation {a}"
  | .poisonUse w => s!"poison or undef used as {w}"
  | .unsupported w => w
  | .budget => "step budget"

/-- A finding as the interpreter reports it (`Machine.add_finding`). -/
structure Fnd where
  kind : String
  line : Nat
  /-- DEFINITE (else SUSPECT): the monitor's tier, which the interpreter's equals when the
  monitor is as tainted as it (`leandiff compare` checks that). -/
  definite : Bool := true
  /-- The witness: threadgroup and thread position. -/
  tg : Dim3
  lid : Dim3
  other : Option (Dim3 × Dim3) := none
  rule : String
  /-- Out of bounds: the allocation, offset, access size. -/
  alloc : Option Nat := none
  offset : Int := 0
  bytes : Nat := 0
  /-- `report_bad`'s use; `useAlloc`: "value stored to" that allocation. -/
  useWhat : String := ""
  useAlloc : Option Nat := none
  originLine : Nat := 0
  /-- The poison-like value is garbage multiplied by an exact zero (`Bad.zero`). -/
  originZero : Bool := false
  /-- An `overflow` value's message: its index in `Run.ovf` (`tagOvf`). -/
  ovf : Option Nat := none
  /-- The allocation is an `alloca` of a function that returned (`Machine.free_alloca`). -/
  afterReturn : Bool := false
  origin : Option Origin := none
  /-- Out of bounds of a thread's `alloca`: its line and size. -/
  allocaLine : Option Nat := none
  allocaSize : Nat := 0
  useLine : Nat := 0
  /-- Barrier divergence: the barrier lines. -/
  lines : List Nat := []
  /-- Barrier divergence: the threads of the first two groups, the number of groups and the
  first group's line. -/
  sizes : List Nat := []
  /-- How often the run met it (`details["count"]`). -/
  count : Nat := 1
  /-- `gep-roundtrip`: the line of the `inbounds` GEP that left its allocation. -/
  gepLine : Nat := 0
  /-- `atomic64-emulation`: the line of the add on the low word. -/
  lowLine : Nat := 0
  /-- Out of bounds through an address only approximate results taint (`is_approx`: the
  interpreter's note "the address depends on an approximate ... result"). -/
  approx : Bool := false
  /-- `misaligned`: the alignment the access claims, and the element size when every element is
  at its natural alignment (SUSPECT, `check_access`). -/
  align : Nat := 0
  elemAligned : Nat := 0
  /-- The text `report_bad` appends to the message of a SUSPECT store of a stale value. -/
  note : String := ""
  /-- The may-write fallback when it was found (`Machine.mw_fallback`, `TSh.mw`; none: not yet
  stamped, `Acc.stamp`). -/
  mw : Option UInt8 := none
  /-- A race (`Machine._race`). -/
  race : Option RaceDet.Info := none
  /-- The use of a racing read's value (`report_bad` of a `race` value): the read's race
  (`Run.racy`), the use and its line; the finding is the race's, at the read's line. -/
  raceUse : Option (Nat × String × Nat) := none
  /-- An access through a raw GPU address (`unresolved-pointer`, `non-resident`, `rawAcc`):
  whether it writes and whether the address is exact; `offset` is the address. -/
  raw : Option (Bool × Bool) := none
  /-- A texture access out of range (`texture._report_oob`): the texture's position, the
  coordinate, mip level and slice. -/
  texture : Option (Nat × Array Nat × Nat × Nat) := none
  deriving Inhabited

/-- A root a write of the kernel may be based on (`loops._written`, `FnCompiler.roots`): a
register (a parameter or an `alloca`), or the allocation of a constant address. -/
inductive WRoot where
  | reg (r : Nat)
  | alloc (id : Nat)
  deriving Inhabited

structure Cfg where
  ops : Ops Concrete.Priv
  prog : Prog
  mp : MProg
  env : Env Concrete.Priv
  cd : GroupEval.Codec
  cap : Nat
  /-- Static initialisers may populate `constant` (`addrspace(2)`) globals before kernel entry. -/
  inInit : Bool := false
  shared : Std.HashMap Nat AInfo
  zero : Ty → R Val
  /-- Allocations whose tensor extent the program declared (`oob-annotated`). -/
  annotated : Std.HashSet Nat := {}
  /-- Per function and block: a tainted branch there decides a synchronisation (`RaceDet.ctlSync`). -/
  ctlSync : Array (Array Bool) := #[]
  /-- Stored pointers and views of one MTLBuffer (`LeanEval.stored`): the pointer the recording
  maps a raw GPU address to (`Machine.translate_gpu_address`; one in a buffer not made resident:
  `Monitor.Env.nonres`); the allocation holding a view's bytes and the view's offset in it
  (`Machine._link_views`). -/
  gpu : Int → Option Ptr := fun _ => none
  view : Nat → Option (Nat × Nat) := fun _ => none
  /-- Function constant globals: allocation id -> whether defined in `MTLFunctionConstantValues`
  (used by `air.is_function_constant_defined`). -/
  fcDefined : Std.HashMap Nat Bool := {}
  /-- Raytracing acceleration-structure handle allocation ids (`Sem.Raytracing`). -/
  rtHandles : Std.HashSet Nat := {}
  /-- Lines of the instructions with a `ptrtoint` constant operand (`LeanEval.ptrLines`): the
  interpreter's address of a global is tainted (`Machine.const_expr`), so is their result. -/
  ptrLines : Std.HashSet Nat := {}
  /-- The roots of every write of the kernel (`loops._written`; none: one is unknown). -/
  written : Option (Array WRoot) := none
  /-- Lines of `volatile` loads. -/
  volatile : Std.HashSet Nat := {}
  /-- The launch's textures (`Sem.Texture`). -/
  tex : Array Check.Texture.Tex := #[]
  /-- Stage D's reference run (`Sem.DiffExec`): its approximations, Monte-Carlo perturbation,
  merged-load model and probes. -/
  dx : Option DiffExec.Opts := none
  /-- The used buffer arguments the launch never binds (`LeanEval.Setup.unbound`): kernel
  parameter index to the empty allocation the interpreter makes for it; `kfn`, the kernel's
  function. Such an argument is null, as on the GPU, but Metal does not say what an unbound
  index holds: an access through it is SUSPECT (`unboundFnd`). -/
  unbound : Std.HashMap Nat Nat := {}
  /-- True on Neural Accelerator GPUs (Apple10+/Apple11 M6): cooperative tensor layouts and
  half/bfloat `matmul2d`/`convolution2d` accumulation are approximate unless verified. -/
  nax : Bool := false
  naxCoopVerified : Bool := false
  naxConvVerified : Bool := false
  kfn : Nat := 0

/-- A raw GPU address (`Machine.is_raw_gpu_address`): id 0 from `2^32` on (the null region's
top and the reserved ids 1 to 255, `Ptr.ofAddr`). -/
def isRaw (q : Ptr) : Bool := q.alloc == 0 && (2 ^ 32 : Int) ≤ q.off && q.off < 2 ^ 48

/-- `q` at the bytes it reaches: in the allocation holding them when it is a view
(`Cfg.view`). -/
def Cfg.viewOf (c : Cfg) (q : Ptr) : Ptr :=
  match c.view q.alloc with
  | some (h, at_) => ⟨h, at_ + q.off⟩
  | none => q

/-- The pointer to the bytes `v` reaches (a raw address translated, a view's in its holder), for
the NaN marks (`Alloc.nan` is shared by the views, `Machine.nan_stored`). -/
def Cfg.home (c : Cfg) (v : Val) : Val :=
  match v with
  | .ptr as q =>
    if isRaw q then match c.gpu q.off with
      | some q' => .ptr as (c.viewOf q')
      | none => v
    else .ptr as (c.viewOf q)
  | _ => v

/-- An atomic the scheduler has yet to answer (`Machine.atomic_access`): what it does to the
shadows once it is known whether it wrote. -/
structure PendAt where
  alloc : Nat
  off : Nat
  n : Nat
  space : Nat
  /-- The old bytes' shadow (`state_shadow`). -/
  osh : Sh
  /-- The shadow it stores when it writes (`store_value`) and the findings that store makes. -/
  ns : Sh
  fnds : Array Fnd := #[]
  /-- A plain atomic store (`store_only`). -/
  storeOnly : Bool := false
  /-- The register of its result (0: none). -/
  dst : Nat := 0
  /-- The float format of the value (`nan_stored`). -/
  fk : Option FKind := none
  /-- An `air.atomic` compare-exchange: where a failure writes the old value back
  (`store_slow`). -/
  back : Option (Nat × Nat) := none
  /-- The access is tainted (path or address). -/
  taint : Bool := false
  /-- A compare-exchange whose old or expected value is not exact: whether it writes depends on
  unknown data, so its write is recorded tainted (`atomic_access`'s `dep`). -/
  cmpTaint : Bool := false
  /-- The answer: the bytes it wrote, if any (`none`: not answered yet). -/
  got : Option (Option ByteArray) := none
  /-- Its memory order, scope and flags (`Machine.sync_atomic`). -/
  sem : RaceDet.Sem := RaceDet.relaxed
  deriving Inhabited

/-- The atomic writers of a location (`Machine.awr`): the threadgroups (at most two), the
barrier epoch and threads (at most two) of the last writes, the last writer's threadgroup.
Threadgroups are `lin + 1`, 0 for the static initialisers. -/
structure Awr where
  lins : Array Nat := #[]
  epoch : Nat
  tids : Array Nat := #[]
  last : Option Nat := none

/-- What an atomic is for `_schedule_dependent`. -/
inductive AKind where
  | load | store | rmw
  deriving BEq

/-- `Machine._schedule_dependent`: may the value atomic `k` of thread `tid` of threadgroup `lin`
in barrier epoch `ep` returns at location `key` be another under another schedule (a
read-modify-write: always; a load: when another thread wrote it atomically and no barrier orders
that write before the load)? With the writers of the location after it. -/
def schedDep (aw : Std.HashMap (Nat × Nat × Nat) Awr) (key : Nat × Nat × Nat) (lin ep tid : Nat)
    (k : AKind) : Std.HashMap (Nat × Nat × Nat) Awr × Bool :=
  let w? := aw.get? key
  let dep := match k, w? with
    | .rmw, _ => true
    | .load, some w => w.lins.size > 1 || !w.lins.contains lin || w.tids.size > 1 ||
        (w.epoch == ep && w.tids.any (· != tid))
    | _, _ => false
  if k == .load then (aw, dep) else
  let w := w?.getD { epoch := ep }
  let lins := if w.lins.size < 2 && !w.lins.contains lin then w.lins.push lin else w.lins
  let tids := if w.epoch != ep || w.last != some lin then #[] else w.tids
  let tids := if !tids.contains tid && tids.size < 2 then tids.push tid else tids
  (aw.insert key { lins, epoch := ep, tids, last := some lin }, dep)

/-- `loops.prove_cycle` running past the step budget: Brent's cycle detection
over the thread's block entries (`_run`). Allocations are keyed by their id. -/
structure Proof where
  /-- The block entered when the budget ran out: its first line, the thread's steps then. -/
  line : Nat
  steps0 : Nat
  /-- What the kernel's writes may change (`wkeys`). -/
  wkeys : Std.HashSet Nat
  power : Nat := 1
  lam : Nat := 1
  snapPc : Nat
  snap : Array Val
  loaded : Std.HashSet Nat := {}
  stored : Std.HashSet Nat := {}
  lines : Std.HashSet Nat
  /-- Instructions since the snapshot, block entries so far, steps at this block's entry. -/
  steps : Nat := 0
  entries : Nat := 0
  entry : Nat
  /-- A register whose shadow the next step checks (a load answered by the scheduler). -/
  chk : Nat := 0
  /-- The outcome: `none` while it runs; `some none` no proof; `some (some (period, steps,
  lines))` a repeated state. -/
  result : Option (Option (Nat × Nat × Array Nat)) := none
  /-- The instruction at the thread's pc passed `proofPre` (`fnext.go`). -/
  gated : Bool := false
  deriving Inhabited

/-- `loops.MAX_ENTRIES`. -/
def maxEntries : Nat := 2 ^ 16

/-- A thread: the evaluator's, its register shadows, and whether it waits to be scheduled. -/
structure FT where
  g : Th
  sh : TSh
  lazy : Bool := true
  /-- The address and line of this thread's last 32-bit `air.atomic.global.add`
  (`Machine.note_add32`). -/
  lastAdd : Option (Loc × Nat) := none
  /-- The path was tainted when it reached the barrier it waits at. -/
  barTaint : Bool := false
  /-- The access asked of the scheduler goes through a view (`Cfg.view`): the view, its holder
  and its offset there; a race it makes names the view (`Run.access`, `Rec.Views`). -/
  via : Option (Nat × Nat × Nat) := none
  /-- Lines of loads at which the monitor made an uninitialised or stale value (`runTg`'s end
  check). -/
  seen : Std.HashSet Nat := {}
  /-- A scalar load read partly initialised bytes (`Bad.part`): the instructions that narrow
  such a value are followed (`narrow`). -/
  partRead : Bool := false
  /-- Lines of such loads whose value went where the finder does not follow it (a `bitcast` to a
  vector, `compile.c_bitcast`'s lanes). -/
  partLines : Std.HashSet Nat := {}
  /-- The `alloca` line of each of this thread's private allocations. -/
  allocas : Std.HashMap Nat Nat := {}
  /-- It waits at a collective: its operands' shadows (empty: all exact), which give the
  result's (`fireColl`). -/
  collIn : Array Shd := #[]
  /-- Its atomic, waiting for the scheduler's answer. -/
  pendAt : Option PendAt := none
  /-- The shared access it requests (`Machine.rec`): tainted (the path or the address), a plain
  load. -/
  rtaint : Bool := false
  plain : Bool := false
  /-- The fence it requests (`Machine.sync_fence`). -/
  fence : Option RaceDet.Sem := none
  /-- Past its step budget: the proof of non-termination running (`Proof`). -/
  proof : Option Proof := none
  /-- Its shared load reads an allocation a NaN was stored to: the type, whose non-float leaves
  the scheduler checks against the loaded bytes (`nanBits`). -/
  nanLd : Option Ty := none
  /-- It waits to run the tensor operation at its pc (`tensorGo`). -/
  tens : Bool := false
  /-- Its steps when the scheduler last released it: an interpreter stop does not count the
  steps of the stopped thread since (`Machine.run_thread`). -/
  seg : Nat := 0
  /-- Its store is a texture write's, which the interpreter does not record (`Texture.Ans`). -/
  quiet : Bool := false
  /-- Spec-ULP enclosing intervals for registers holding approximate math results (`Sem.SpecUlp`). -/
  ivs : Std.HashMap Nat SpecUlp.Interval := {}

instance : Inhabited FT := ⟨{ g := default, sh := default }⟩

/-- What a thread's run collects: new findings, and the writes through a non-exact address or
in a tainted region, each of which may taint every writable byte (`Machine.taint_writes`). -/
structure Acc where
  fs : Array Fnd := #[]
  mw : Nat := 0
  /-- Allocations a float NaN was stored to (`Alloc.nan`, kept across threads by the run loop):
  the interpreter makes the non-float loads of NaN bits there APPROX (`nanBits`). -/
  nan : Std.HashSet Nat := {}
  /-- A load read a byte the interpreter holds tainted (`Machine.read_tainted`, `readsTainted`). -/
  rt : Bool := false
  /-- The strongest may-write fallback so far (`TSh.mw`), and how many of `fs` carry it. -/
  lvl : UInt8 := 0
  stamped : Nat := 0
  /-- The atomic writers by location (`Machine.awr`), kept across threads by the run loop: by
  threadgroup (`Awr`; 0 for device memory), allocation and offset. -/
  awr : Std.HashMap (Nat × Nat × Nat) Awr := {}
  /-- The threadgroup (`Awr`) and its barrier epochs (total, device-ordered, threadgroup-ordered). -/
  lin : Nat := 0
  epoch : Nat := 0
  epDev : Nat := 0
  epTg : Nat := 0
  /-- A tainted branch decided a synchronisation (`RaceDet.St`). -/
  syncTaint : Bool := false
  /-- The messages of the poison values instructions made (`tagOvf`), kept across threads by
  the run loop. -/
  ovf : Array String := #[]
  /-- `alloca`s freed so far by returns, in every thread (`Machine.free_uids`). -/
  frees : Nat := 0
  /-- Per allocation and offset of a 64-bit value, the threads that added to its two words
  (`Machine.emu64`). -/
  emu64 : Std.HashMap (Nat × Nat) (Array (Dim3 × Dim3)) := {}
  /-- The launch made an `oob-write` finding (`loops._oob_write`). -/
  oobw : Bool := false
  /-- The textures' written texels and dirty textures, kept across threads by the run loop. -/
  tex : Texture.Dyn := {}
  /-- Stage D's probes (`Cfg.dx`), kept across threads by the run loop. -/
  dx : DiffExec.Probe := {}
  /-- `airlean explain`'s trace of one thread (`WitTrace`), kept across threads by the run loop. -/
  tr : Option WitTrace := none

/-- The findings so far were made under may-write fallback `lvl`, raised to `l` now. -/
def Acc.stamp (a : Acc) (l : UInt8) : Acc :=
  let fs := if a.stamped == a.fs.size then a.fs
    else (List.range' a.stamped (a.fs.size - a.stamped)).foldl
      (fun fs i => fs.modify i fun f => { f with mw := some a.lvl }) a.fs
  { a with fs, stamped := fs.size, lvl := max a.lvl l }

/-- Does a load of `n` bytes at `off` of allocation `id` read a byte in the interpreter's state 2
(initialised, generated or tainted, not poison-like or stale), which sets `Machine.read_tainted`
(`_leaf_shadow`, `state_shadow`)? -/
def readsTainted (ms : MemShs) (id : Nat) (off : Int) (n : Nat) : Bool :=
  match ms.get? id with
  | some (cell, _) =>
    let o := off.toNat
    off ≥ 0 && cell.readsTainted o n
  | none => true

/-- A use of uninitialised threadgroup memory, reported at the end of the threadgroup
(`Run.tgUninit`): it ends a `WitTrace` only there. -/
def lateUninit (w : WitTrace) (f : Fnd) : Bool :=
  f.kind == "uninit-read" && f.origin.any fun o => o.allocaLine.isNone && w.late.contains o.alloc

/-- What one run of a thread gives: its request, the byte shadows, what it collected. -/
structure Res where
  y : Yield FT Mem
  ms : MemShs
  acc : Acc
  /-- The thread when it made the request. -/
  ft : FT

instance : Inhabited Res := ⟨⟨.done default, {}, {}, default⟩⟩

/-- The continuation of an event: wait for the scheduler (`FT.lazy`), with the shadows of now. -/
def cont (ft : FT) (th : Th) : FT := { ft with g := th, lazy := true }

/-- `cont` with the evaluator's thread answered by `k`, taken out of `ft` first (so that the
answer updates its registers in place). -/
@[inline] def cont' (ft : FT) (k : Th → Th) : FT :=
  let g := ft.g
  cont { ft with g := default } (k g)

/-- A request of the evaluator's thread as one of the finder's thread `ft`. -/
def lift (ft : FT) : Yield Th Mem → Yield FT Mem
  | .load l n line s k => .load l n line (cont ft s) fun ft bs => cont' ft fun g => k g bs
  | .store l b line s => .store l b line (cont ft s)
  | .atomic l n u o sc line s k => .atomic l n u o sc line (cont ft s) fun ft bs =>
    let ft := cont' ft fun g => k g bs
    match ft.pendAt with
    | some p => { ft with pendAt := some { p with got := some (u bs) } }
    | none => ft
  | .fence fl o sc s => .fence fl o sc (cont ft s)
  | .coll site prio co args s k => .coll site prio co args (cont ft s) fun ft o => cont' ft fun g => k g o
  | .barrier site prio fl s => .barrier site prio fl (cont ft s)
  | .spin l v line s => .spin l v line (cont ft s)
  | .done s => .done (cont ft s)
  | .fault f line s => .fault f line (cont ft s)

/-- The scheduler's `next` for threads it releases: they wait to be picked (`FT.lazy`). -/
def lazyNext (ft : FT) : Yield FT Mem :=
  if ft.lazy then .fence 0 .monotonic 0 { ft with lazy := false, seg := ft.g.t.steps }
  else .fault (.unsupported "finder: a thread ran outside its turn") 0 ft

/-- `2^39`, the interpreter's window of an allocation (`state.WILD`). Not inlined: the compiler
builds a literal this large from its decimal string at every use. -/
@[noinline] def wildOff : Nat := 2 ^ 39

def stop {α : Type} (why : String) : Except String α := .error why

/-- `report_bad`'s note on a stored overflowing value. -/
def dataOnly : String := " (data only: wraps on hardware)"

def badRule : Kind → String
  | .uninit => "uninit-use" | .inactive => "inactive-lane-use" | .stale => "stale-tensor-use"
  | _ => "poison-use"

def useStr (k : Kind) : Use → String
  | .address => "memory address"
  | .divisor => "divisor"
  | .branch _ => if k.garbage then "branch condition controlling device-memory writes"
      else "branch condition"
  | .store => "value stored"

/-- Where an uninitialised or stale value was read (`Bad.loc`, the interpreter's `Bad.msg` and
`Bad.addr`): a shared allocation, or one of this thread's `alloca`s (private ids start at
`2^23`, `LeanEval.thread`; another thread's is not known here). -/
def originOf (ft : FT) (b : Bad) : Option Origin := do
  let (a, off, n) ← b.loc
  if a < 2 ^ 23 then return { alloc := a, off := off, bytes := n }
  let l ← ft.allocas.get? a
  let pm := ft.g.pm
  return { alloc := a, off := off, bytes := n, allocaLine := some l,
           allocaSize := ((pm.mem.get? (a - pm.base + firstId)).map (·.size)).getD 0 }

/-- A monitor finding as the interpreter's (`.error`: the run must fall back). `gep`: the line
of the `gep-oob` value an access in bounds went through (`gep-roundtrip`), `acc` that access
(pointer and size) when it is known. -/
def conv (ann : Std.HashSet Nat) (ft : FT) (useLine : Nat) (useAlloc : Option Nat)
    (gep : Option Nat) (acc : Option (Ptr × Nat)) (f : Monitor.Finding) : Except String Fnd :=
  let ctx := ft.g.t.ctx
  let base : Fnd := { kind := f.kind, line := f.line, tg := ctx.tg, lid := ctx.lid, rule := "",
                      definite := f.tier == .definite }
  match f.basis with
  | .use p s u => match s.bad with
    | some b =>
      -- the value of a racing read (`report_bad`): the race is DEFINITE now, unless the path is
      -- tainted (`Run.add`)
      if b.kind == .race then
        let definite := !p.high && !b.taint
        let ua := if u == .store then useAlloc else none
        match b.loc with
        | some (i, _, _) =>
          .ok { base with kind := "race", line := b.line, definite, useAlloc := ua,
                          raceUse := some (i, useStr b.kind u, useLine) }
        | none => stop "a race value without its race"
      else
      let ua := if u == .store then useAlloc else none
      -- overflowing data only wraps on the GPU (`report_bad`: after the destination's name)
      let what := useStr b.kind u ++ (if b.kind == .overflow && u == .store then dataOnly else "")
      let f := { base with rule := badRule b.kind, useWhat := what, useAlloc := ua,
                           originLine := b.line, originZero := b.zero, useLine,
                           ovf := if b.kind == .overflow then b.loc.map (·.1) else none }
      if b.kind == .uninit || b.kind == .stale then
        if ft.partLines.contains b.line then
          stop s!"a value read from partly initialised bytes at line {b.line}"
        else match originOf ft b with
        | some o =>
          -- a stale value from an allocation whose extent the program declared
          let kind := if b.kind == .stale && ann.contains o.alloc then "oob-annotated" else f.kind
          .ok { f with origin := some o, kind }
        | none => stop s!"where the value read at line {b.line} was read"
      else .ok f
    | none => stop "use finding without a poison-like value"
  | .div .. => .ok { base with rule := "div-by-zero" }
  | .divOverflow .. => .ok { base with rule := "sdiv-overflow" }
  | .unreachable _ => .ok { base with rule := "unreachable" }
  | .access .. => stop s!"access fault in thread memory at line {f.line}"
  | .unknown => match gep with
    | some g => if f.kind == "oob-read" || f.kind == "oob-write" then
        .ok { base with rule := "gep-roundtrip", gepLine := g, alloc := acc.map (·.1.alloc),
                        offset := (acc.map (·.1.off)).getD 0, bytes := (acc.map (·.2)).getD 0 }
      else stop s!"{f.kind} at line {f.line}"
    | none => stop s!"{f.kind} at line {f.line}"

/-- An out-of-bounds access of `n` bytes at `q` of a shared allocation through an address with
shadow `a` (`check_access`). -/
def accessFnd (ctx : ThreadCtx) (kind : String) (line : Nat) (pa : Path) (a : Sh) (q : Ptr)
    (n : Nat) : Except String Fnd :=
  let f := Finding.access kind line pa a
  .ok { kind, line, tg := ctx.tg, lid := ctx.lid, rule := "out-of-bounds",
        alloc := some q.alloc, offset := q.off, bytes := n, definite := f.tier == .definite,
        approx := a.bad.isNone && a.lvl == .apx,
        gepLine := match a.bad with
          | some b => if b.kind == .gepOob then b.line else 0
          | none => 0 }

/-- A write to read-only `constant` (`addrspace(2)`) memory (`rule := "constant-write"`). -/
def constWriteFnd (ctx : ThreadCtx) (line : Nat) (pa : Path) (a : Sh) (q : Ptr) (n : Nat) :
    Except String Fnd :=
  (accessFnd ctx "oob-write" line pa a q n).map fun f => { f with rule := "constant-write" }

/-- `llvm.memcpy` with overlapping source and destination ranges on the same canonical allocation
is immediate UB (LLVM LangRef `llvm.memcpy`). DEFINITE only on an untainted path when both
addresses and length are exact and non-poison-like. -/
def memcpyOverlapFnd (ctx : ThreadCtx) (line : Nat) (pa : Path) (sd ss sn : Sh) : Fnd :=
  let j := (sd.join ss).join sn
  let exact := !pa.high && j.isExact && j.bad.isNone
  { kind := "memcpy-overlap", line, tg := ctx.tg, lid := ctx.lid, rule := "poison-use",
    definite := exact, useWhat := "overlapping llvm.memcpy", useLine := line, originLine := line }

/-- Whether `name` is an `llvm.memcpy` whose canonicalized `(dst, src)` ranges overlap on a
non-null allocation (`llvm.memmove` always returns `false`). -/
def isOverlappingMemcpy (c : Cfg) (name : String) (args : Array Val) : Bool :=
  if !name.startsWith "llvm.memcpy" then false
  else match args[0]?.map c.home, args[1]?.map c.home, GroupEval.natArg args[2]? with
    | some (.ptr _ qd), some (.ptr _ qs), some n =>
      Concrete.rangesOverlap qd.alloc qd.off qs.alloc qs.off n
    | _, _, _ => false

/-- The interpreter's `WILD` address (`state.WILD`), as a raw pointer. -/
def wild : Int := -2 ^ 63

/-- The interpreter's allocation uid of the address of `p` (`p >> PTR_SHIFT`; `Ptr.toAddr?`). -/
def addrUid (p : Ptr) : Int :=
  if p.alloc == 0 then p.off / 2 ^ 40 else p.alloc + (2 ^ 39 + p.off) / 2 ^ 40

/-- Did a GEP from `b` to `q` leave the base's window (`compile._gep_far`)? Then the
interpreter's result is `WILD`, its shadow tainted. Raw addresses (uids below `RAW_UIDS`) are
exact. -/
def gepFar (b q : Ptr) : Bool :=
  let (ub, uq) := (addrUid b, addrUid q)
  ub != uq && !(0 ≤ ub && ub < firstId && 0 ≤ uq && uq < firstId)

/-- `taint_shadow` of a scalar: tainted, a poison-like value kept (`FinderSoundSh`). -/
@[inline] def taintOne (x : Sh) : Sh := { lvl := .gen, bad := x.bad.map ({ · with taint := true }) }

/-- `taint_shadow`. -/
def taintSh (s : Shd) : Shd := s.map taintOne

/-- The result of an instruction with a `ptrtoint` constant operand joins its taint
(`Cfg.ptrLines`, `FinderSoundSh`). -/
@[inline] def ptrSh (x : Sh) : Sh := match x.bad with
  | some b => { x with bad := some { b with taint := true } }
  | none => { x with lvl := x.lvl.join .gen }

/-- `_racy_shadow` of a scalar: the race `b` (already established as DEFINITE at the racing
load), keeping the loaded value's `lvl` so bit-dependent checks stay SUSPECT while `b.taint`
tracks whether the race's propagation to a use is later tainted (`FinderSoundSh`). -/
@[inline] def racySh (b : Bad) (x : Sh) : Sh :=
  { x with bad := some b }

/-- An access of `n` bytes through null or a small raw address `q` (`check_access`: the
interpreter's null allocation, of size 0 and based at `2^39`), with an exact address: other
raw addresses may alias an allocation or be a GPU address there. -/
def nullFnd? (ctx : ThreadCtx) (kind : String) (line : Nat) (pa : Path) (a : Sh) (q : Ptr)
    (n : Nat) : Option Fnd :=
  -- (or `WILD` from a GEP far out of its window, tainted: `gepFar`)
  let wildPtr := wild ≤ q.off && q.off < wild + 2 ^ 39
  if q.alloc == 0 && ((0 ≤ q.off && q.off < 2 ^ 39 && a.isExact) || wildPtr) &&
      a.bad.all (·.kind == .gepOob) then
    some { kind, line, tg := ctx.tg, lid := ctx.lid, rule := "null-access", alloc := some 0,
           offset := q.off - 2 ^ 39, bytes := n,
           definite := (Finding.access kind line pa a).tier == .definite,
           gepLine := match a.bad with
             | some b => if b.kind == .gepOob then b.line else 0
             | none => 0 }
  else none

/-- The roots of address operand `o` of function `fn` (`opndRoots`; none: unknown). -/
def rootsAt (c : Cfg) (fn : Nat) (o : Option Opnd) : Option (Array Root) :=
  match o, (c.mp.fns[fn]?).getD none with
  | some o, some mf => opndRoots mf o
  | _, _ => none

/-- May a null address with roots `rs` in function `fn` be an unbound buffer argument's? When
the launch has one: roots unknown, a parameter of a function other than the kernel, or one of
the unbound arguments. -/
def mayBeUnbound (c : Cfg) (fn : Nat) (rs : Option (Array Root)) : Bool :=
  !c.unbound.isEmpty && match rs with
  | some rs => rs.any fun | .param i => fn != c.kfn || c.unbound.contains i | .global _ => false
  | none => true

/-- Finding `x` of an access through null at operand `o` of function `fn`: SUSPECT when the null
may be an unbound buffer argument's (`mayBeUnbound`; Metal does not say what an unbound index
holds), and then, when the roots name exactly one of them, the interpreter's out-of-bounds access
of its empty allocation (`Machine.check_access` on an "unbound" allocation). Only a null the
recording proves (`setBuffer:nil`, a constant) stays DEFINITE (`unboundFnd_definite`). -/
def unboundFnd (c : Cfg) (fn : Nat) (o : Option Opnd) (x : Fnd) : Fnd :=
  let rs := rootsAt c fn o
  if !mayBeUnbound c fn rs then x else
  let one := match rs with
    | some #[.param i] => if fn == c.kfn then c.unbound.get? i else none
    | _ => none
  match one with
  | some id => { x with rule := "out-of-bounds", alloc := some id, offset := x.offset + 2 ^ 39,
                        definite := false }
  | none => { x with definite := false }

/-- A null access stays DEFINITE only when it was and its null cannot be an unbound buffer
argument's. -/
theorem unboundFnd_definite {c : Cfg} {fn : Nat} {o : Option Opnd} {x : Fnd}
    (h : (unboundFnd c fn o x).definite = true) :
    x.definite = true ∧ mayBeUnbound c fn (rootsAt c fn o) = false := by
  unfold unboundFnd at h
  dsimp only at h
  split at h
  · next hm => simp_all
  · split at h <;> simp at h

/-- The line of the `gep-oob` value of an address with shadow `a`. -/
def gepOf (a : Sh) : Option Nat := match a.bad with
  | some b => if b.kind == .gepOob then some b.line else none
  | none => none

def convAll (ann : Std.HashSet Nat) (ft : FT) (line : Nat) (fs : Array Monitor.Finding)
    (useAlloc : Option Nat := none) (gep : Option Nat := none) (acc : Option (Ptr × Nat) := none) :
    Except String (Array Fnd) :=
  fs.mapM (conv ann ft line useAlloc gep acc)

/-- A texture call's finding (`Texture.TF`) as the interpreter's: `report_bad` with the call's
use text, `_report_oob`. -/
def texFnd (ann : Std.HashSet Nat) (ft : FT) (line : Nat) : Texture.TF → Except String Fnd
  | .bad s use u note => do
    let some f := Monitor.Finding.use? line ft.sh.path s u | stop s!"a texture use at line {line}"
    let x ← conv ann ft line none none none f
    -- overflowing data only wraps on the GPU (`report_bad`)
    let use := if u == .store && s.bad.any (·.kind == .overflow) then
      use ++ " (data only: wraps on hardware)" else use
    let x := { x with note, definite := x.definite && note.isEmpty }
    pure (match x.raceUse with
      | some (i, _, ul) => { x with raceUse := some (i, use, ul) }
      | none => { x with useWhat := use, useAlloc := none })
  | .oob w k coord lod sl =>
    let ctx := ft.g.t.ctx
    pure { kind := if w then "oob-write" else "oob-read", line, tg := ctx.tg, lid := ctx.lid,
           rule := "", definite := false, texture := some (k, coord, lod, sl) }
  | .race w ow k coord lod sl otg olid oline exact =>
    let ctx := ft.g.t.ctx
    pure { kind := "race", line, tg := ctx.tg, lid := ctx.lid, other := some (otg, olid),
           rule := "race-texture", definite := exact, texture := some (k, coord, lod, sl),
           sizes := [if w then 1 else 0, if ow then 1 else 0, oline] }

/-- The largest leaf of a loaded or stored type (`machine._elem_size`). -/
def maxLeaf : LTree → Nat
  | .leaf _ n _ => n
  | .node xs => xs.attach.foldl (fun m ⟨x, _⟩ => max m (maxLeaf x)) 0
  | .run _ _ _ n _ => n

/-- A misaligned access of `n` bytes of type `ty` at `off` of allocation `id` (`abase`: where the
allocation's view starts in its MTLBuffer) claiming alignment `al`, through an address with shadow
`a` (`check_access`): SUSPECT when the path or the address is not exact, or when every element is
at its natural alignment. -/
def misFnd (L : Layout) (ctx : ThreadCtx) (line : Nat) (pa : Path) (a : Sh) (ty : Ty) (id : Nat)
    (off : Int) (n abase al : Nat) : Fnd :=
  let elem := ((ltree L 64 ty 0).map maxLeaf).getD n
  let o := off + abase
  let elemOk := elem < al && o % elem == 0
  { kind := "misaligned", line, tg := ctx.tg, lid := ctx.lid, rule := "misaligned",
    alloc := some id, offset := off, bytes := n, align := al,
    elemAligned := if elemOk then elem else 0,
    definite := !pa.high && a.isExact && a.bad.isNone && !elemOk }

/-- Note the uninitialised and stale values a load at `line` with shadow `s` made (`FT.seen`),
and whether a scalar one read partly initialised bytes (`FT.partRead`; not of an atomic, whose
result the interpreter never narrows, `FnCompiler._exact_part`). -/
def noteOrigin (ft : FT) (line : Nat) (s : Shd) (load : Bool := true) : FT :=
  let one (ft : FT) (x : Sh) (scalar : Bool) : FT := match x.bad with
    | some b =>
      if b.line != line || !(b.kind == .uninit || b.kind == .stale) then ft
      else { ft with seen := ft.seen.insert line, partRead := ft.partRead || (scalar && b.part.isSome) }
    | none => ft
  match s with
  | .one x => one ft x load
  | .many xs => xs.foldl (fun ft x => one ft x.summary false) ft

/-- `FnCompiler._part_op`: the operand and `(keep, shift, fill, sign)` of a `trunc` to an
integer, or an `and`, `lshr` or `ashr` with a constant, without flags. -/
def partOp : POp → Option (Opnd × UInt64 × UInt64 × UInt64 × UInt64)
  | .cast .trunc [] _ (.int w) a _ => if w ≤ 64 then some (a, mask w, 0, 0, 0) else none
  | .ibin o [] (.int w) a (.const (.int _ k)) =>
    if w ≤ 64 then
      let m := mask w
      let k := k &&& m
      match o with
      | .and => some (a, k, 0, 0, 0)
      | .lshr | .ashr =>
        if k.toNat ≥ w then none
        else some (a, m &&& ~~~((1 <<< k) - 1), k,
          if o == .ashr && w - k.toNat < 64 then m &&& ~~~((1 <<< (w - k.toNat).toUInt64) - 1) else 0,
          (w - 1).toUInt64)
      | _ => none
    else none
  | _ => none
where
  mask (w : Nat) : UInt64 := if w ≥ 64 then 0xFFFFFFFFFFFFFFFF else (1 <<< w.toUInt64) - 1

/-- `FnCompiler._exact_part`: register `o` of function code `code` holds an integer load's value
through `zext`s and `partOp`s only, so its `Bad.part` is exact. -/
def exactPartFuel (code : Array PI) : Nat → Opnd → Bool
  | 0, _ => false
  | fuel + 1, .reg r => match (code.find? (·.dst == r)).map PI.op with
    | some (POp.load (.int w) _ _) => w ≤ 64
    | some (POp.cast .zext [] _ (.int w) a _) => w ≤ 64 && exactPartFuel code fuel a
    | some op => match partOp op with
      | some (a, _) => exactPartFuel code fuel a
      | none => false
    | none => false
  | _, .const _ => false

def exactPart (code : Array PI) (o : Opnd) : Bool :=
  exactPartFuel code (code.size + 1) o

/-- `compile.part_shadow` of a value with shadow `x` and poison-like value `b`: none when every
bit kept was initialised. -/
def partShadow (x : Sh) (b : Bad) (keep shift fill sign : UInt64) : Sh :=
  match b.part with
  | none => x
  | some (u, t) =>
    let nu := (u &&& keep) >>> shift
    let nt := (t &&& keep) >>> shift
    let nu := if fill != 0 && (u >>> sign) &&& 1 == 1 then nu ||| fill else nu
    let nt := if fill != 0 && (t >>> sign) &&& 1 == 1 then nt ||| fill else nt
    if nu == 0 then { lvl := if b.taint || nt != 0 then x.lvl.join .gen else .exact }
    else if nu == u && nt == t then x
    else { x with bad := some { b with part := some (nu, nt) } }

/-- After instruction `ins` of a thread that read partly initialised bytes (`FT.partRead`): the
interpreter copies a `zext`'s operand shadow (`c_zext`) and narrows the value of a `partOp` with
an exact part (`part_shadow`); the monitor's shadow of both lost the part. -/
def narrow (code : Array PI) (ft : FT) (ins : PI) : FT :=
  let regs := ft.sh.regs
  let set (s : Sh) : FT :=
    { ft with sh := { ft.sh with regs := regs.setIfInBounds ins.dst (writeSh ft.sh.path (.one s)) } }
  let part? (a : Opnd) : Option (Sh × Bad) := match shOf regs a with
    | .one x => match x.bad with
      | some b => if b.part.isSome then some (x, b) else none
      | none => none
    | _ => none
  match ins.op with
  | .cast .zext _ _ (.int w) a _ =>
    if w ≤ 64 then match part? a with
      | some (x, _) => set x
      | none => ft
    else ft
  | .cast .bitcast _ _ (.vec n e) a _ => match part? a with
    | some (x, b) =>
      if !exactPart code a then ft else
      match e with
      | .int eb =>
        if eb == 0 || n * eb > 64 then { ft with partLines := ft.partLines.insert b.line }
        else
          -- integer lanes: each the bits it holds (`c_bitcast`'s `part_shadow` per lane)
          let lanes := (List.range n).toArray.map fun i =>
            Shd.one (partShadow x b ((partOp.mask eb) <<< (i * eb).toUInt64) (i * eb).toUInt64 0 0)
          { ft with sh := { ft.sh with regs := regs.setIfInBounds ins.dst (writeSh ft.sh.path (.many lanes)) } }
      | _ => { ft with partLines := ft.partLines.insert b.line }
    | none => ft
  | op => match partOp op with
    | some (a, keep, shift, fill, sign) => match part? a with
      | some (x, b) => if exactPart code a then set (partShadow x b keep shift fill sign) else ft
      | none => ft
    | none => ft

/-- Does the value hold a float NaN (`fp.arith_nan` of a stored value)? -/
def hasNaN : Val → Bool
  | .flt k b =>
    let e := match k with
      | .half => (b >>> 10) &&& 0x1F == 0x1F && b &&& 0x3FF != 0
      | .bfloat => (b >>> 7) &&& 0xFF == 0xFF && b &&& 0x7F != 0
      | .float => (b >>> 23) &&& 0xFF == 0xFF && b &&& 0x7FFFFF != 0
      | .double => (b >>> 52) &&& 0x7FF == 0x7FF && b &&& 0xFFFFFFFFFFFFF != 0
    e
  | .vec es | .agg es => es.attach.any fun ⟨e, _⟩ => hasNaN e
  | _ => false

def exactSh (s : Shd) : Bool := s.clean

/-- Does type `t` hold a value that is not a float (an integer or a pointer)? -/
def nonFloat (L : Layout) : Nat → Ty → Bool
  | 0, _ => true
  | f + 1, t => match L.resolve t with
    | .float _ => false
    | .vec _ e | .arr _ e => nonFloat L f e
    | .struct es _ => es.any (nonFloat L f)
    | _ => true

/-- A load of `ty` at `q` that reads bits of a NaN stored as a float as something else. -/
def nanLoad (L : Layout) (fs : Acc) (ty : Ty) (v : Val) : Bool :=
  match v with
  | .ptr _ q => fs.nan.contains q.alloc && nonFloat L 64 ty
  | _ => false

/-- The offsets and sizes of the non-float leaves of `ty` at `o` (`codec.leaves` without the
float kinds); none for a type without a layout. -/
def intLeaves (L : Layout) : Nat → Ty → Nat → Option (Array (Nat × Nat))
  | 0, _, _ => none
  | f + 1, t, o => match L.resolve t with
    | .float _ => some #[]
    | .int w => some #[(o, (w + 7) / 8)]
    | .ptr .. => some #[(o, 8)]
    | t@(.vec n e) =>
      match L.resolve e with
      | .int 1 => if n == 0 then some #[] else some #[(o, (n + 7) / 8)]
      | _ => do
        let s ← (L.stride t).toOption
        (List.range n).foldlM (fun acc i => return acc ++ (← intLeaves L f e (o + i * s))) #[]
    | t@(.arr n e) => do
      let s ← (L.stride t).toOption
      (List.range n).foldlM (fun acc i => return acc ++ (← intLeaves L f e (o + i * s))) #[]
    | .struct fs packed => do
      let offs ← (L.fieldOffsets fs packed).toOption
      (fs.zip offs).foldlM (fun acc (ft, fo) => return acc ++ (← intLeaves L f ft (o + fo))) #[]
    | _ => none

/-- The bytes of the canonical NaNs (`machine._NAN_BYTES`). -/
def nanPats : Array (List UInt8) :=
  #[[0, 0, 0xc0, 0x7f], [0, 0, 0xc0, 0xff], [0, 0x7e], [0, 0xfe], [0xc0, 0x7f], [0xc0, 0xff]]

/-- A non-float leaf of a load of `ty` at `off` overlaps the bytes of a canonical NaN, `get`
giving the allocation's bytes (`machine._reads_nan_bits`, its window of three bytes on each side
cut at the allocation's ends); none for a type without a layout. -/
def nanBits (L : Layout) (ty : Ty) (off : Nat) (get : Nat → Option UInt8) : Option Bool := do
  let ls ← intLeaves L 64 ty off
  return ls.any fun (s, n) =>
    let e := s + n
    let w0 := s - 3
    let step : Array UInt8 × Bool → Nat → Array UInt8 × Bool := fun (w, ok) i =>
      if !ok then (w, ok) else match get (w0 + i) with
        | some b => (w.push b, true)
        | none => (w, false)
    let w := ((List.range (e + 3 - w0)).foldl step ((#[] : Array UInt8), true)).1
    nanPats.any fun pat =>
      (List.range (w.size + 1 - pat.length)).any fun i =>
        i + pat.length ≤ w.size && w0 + i < e && w0 + i + pat.length > s &&
          (pat.zipIdx.all fun (b, k) => w[i + k]! == b)

/-- Mark the allocation a stored value with a NaN goes to; a copy carries the mark. -/
def nanStore (fs : Acc) (v ptr : Val) : Acc :=
  match ptr with
  | .ptr _ q => if hasNaN v then { fs with nan := fs.nan.insert q.alloc } else fs
  | _ => fs

def nanCopy (fs : Acc) (ins : PI) (args : Array Val) : Acc :=
  match ins.op, args[0]?, args[1]? with
  | .ext name .., some (Val.ptr _ d), some (Val.ptr _ s) =>
    if (name.startsWith "llvm.memcpy" || name.startsWith "llvm.memmove") && fs.nan.contains s.alloc
    then { fs with nan := fs.nan.insert d.alloc } else fs
  | _, _, _ => fs

/-- The atomic `p` was answered, having written `wrote` (`Machine.atomic_access` after the
access): the bytes get the new value's shadow and the store's findings, the result the old
bytes' shadow, tainted when the value returned is the schedule's choice (`schedDep`); a failed
`air.atomic` compare-exchange writes it back to the expected value. -/
def atomicDone (ft : FT) (p : PendAt) (wrote : Option ByteArray) (ms : MemShs) (fs : Acc) :
    FT × MemShs × Acc :=
  let k : AKind := if p.storeOnly then .store else if wrote.isSome then .rmw else .load
  let ep := if p.space == 3 then fs.epTg else fs.epDev
  let (awr, dep) := schedDep fs.awr (if p.space == 3 then fs.lin else 0, p.alloc, p.off) fs.lin
    ep ft.g.t.ctx.tidx k
  let fs := { fs with awr }
  let (ms, fs) := match wrote with
    | some nb =>
      let fs := { fs with fs := fs.fs ++ p.fnds }
      let fs := match p.fk with
        | some f => if p.ns.isExact && p.ns.bad.isNone && hasNaN (.flt f (GroupEval.word p.n nb))
            then { fs with nan := fs.nan.insert p.alloc } else fs
        | none => fs
      (ms.modify p.alloc fun (cell, sp) => (cell.store p.off p.n p.ns, sp), fs)
    | none => (ms, fs)
  let r := if dep || p.taint || (p.back.isNone && p.cmpTaint) then p.osh.raise else p.osh
  let ms := match p.back, wrote with
    | some (a, o), none =>
      ms.modify a fun (cell, sp) => (cell.store o p.n (if ft.sh.path.high then r.raise else r), sp)
    | _, _ => ms
  let regs := if p.dst == 0 then ft.sh.regs
    else ft.sh.regs.setIfInBounds p.dst (writeSh ft.sh.path (.one r))
  ({ ft with pendAt := none, sh := { ft.sh with regs } }, ms, fs)

/-- The tainted shadow of a value the interpreter makes up (Python shadow 1). -/
def taintedSh : Shd := .one { lvl := .gen }

/-- `intrinsics._LLVM_ORD`: an LLVM ordering as a Metal memory order. -/
def llvmOrd : IR.Ordering → Nat
  | .unordered | .monotonic => 0 | .acquire => 2 | .release => 3 | .acq_rel => 4
  | .seq_cst => 5 | .notatomic => 4

/-- `intrinsics._atomic_sem`: the order, scope and flags of an `air.atomic` call with operands
`as` at these positions, when all are constants (else `_SEM_UNKNOWN`). -/
def airSem (as : Array Opnd) (io isc ifl : Nat) : RaceDet.Sem :=
  let cint (i : Nat) : Option Nat := match as[i]? with
    | some (.const (.int _ b)) => some b.toNat
    | _ => none
  match cint io, cint isc, cint ifl with
  | some o, some sc, some fl => (o, sc, fl, false)
  | _, _, _ => (4, 1, 0, true)

/-- The sem of a fence (`compile.c_fence`: an LLVM fence; `air.atomic.fence(flags, order,
scope)`, `_SEM_UNKNOWN`'s when they are not constants). -/
def fenceSem : POp → RaceDet.Sem
  | .fence o => (llvmOrd o, 3, 3, true)
  | .sync _ _ as _ => airSem as 1 2 0
  | _ => (4, 1, 0, true)

section
variable (c : Cfg)

/-- The function the thread runs. -/
def insFn (t : Thread) : PFn := c.prog.fns.getD t.fn default

/-- The instruction at the thread's pc. -/
def insAt (t : Thread) : PI := (c.prog.fns.getD t.fn default).code.getD t.pc default

/-- Does a tainted branch at the thread's pc decide a synchronisation (`Cfg.ctlSync`)? -/
def ctlSyncAt (t : Thread) : Bool :=
  match c.mp.fns[t.fn]? with
  | some (some mf) => ((c.ctlSync[t.fn]?).bind (·[mf.blockOf.getD t.pc 0]?)).getD false
  | _ => false

/-- At a branch on a non-exact condition (`mw` 2): the textures the tainted region it enters may
write (`Texture.atBranch`), when the launch has textures. -/
def texBranch (ft : FT) (ins : PI) (mw : Nat) (ms : MemShs) (fs : Acc) :
    Except String (MemShs × Acc) :=
  if mw != 2 || c.tex.isEmpty then .ok (ms, fs) else
  match c.mp.fns[ft.g.t.fn]? with
  | some (some mf) => do
    let (dyn, ms) ← Texture.atBranch c.env c.ops c.prog c.tex mf ft.g.t ft.g.pm ft.sh ins fs.tex ms
    pure (ms, { fs with tex := dyn })
  | _ => .error "a tainted branch in a function the monitor does not know"

/-- Continue the thread past its current instruction with result `v` (shadow `s`). -/
def skip (ft : FT) (ins : PI) (v : Option Val) (s : Shd) : FT :=
  let t := ft.g.t
  let regs := match v with
    | some x => t.regs.setIfInBounds ins.dst x
    | none => t.regs
  let shs := if ins.dst == 0 then ft.sh.regs else ft.sh.regs.setIfInBounds ins.dst (writeSh ft.sh.path s)
  { ft with g := { ft.g with t := { t with pc := t.pc + 1, regs } }, sh := { ft.sh with regs := shs } }

/-- Bounds of a shared access: the allocation's info, or none when out of bounds. -/
def sharedAcc (q : Ptr) (n : Nat) : Option AInfo :=
  match c.shared.get? q.alloc with
  | some i => if 0 ≤ q.off ∧ q.off + n ≤ i.size then some i else none
  | none => none

/-- An `n`-byte access through raw GPU address `q` (`isRaw`) with address shadow `a`
(`Machine.check_access`): `.inr` the pointer the recording maps it to, else `.inl` the SUSPECT
finding (`report_unresolved`: the load gives zero, tainted, the store is dropped); none for
another pointer. -/
def rawAcc (ctx : ThreadCtx) (write : Bool) (line : Nat) (pa : Path) (a : Sh) (q : Ptr)
    (n : Nat) : Option (Sum Fnd Ptr) :=
  if !isRaw q then none else
  match c.gpu q.off with
  | some q' => some (.inr q')
  | none =>
    let kind := if c.env.nonres q.off then "non-resident" else "unresolved-pointer"
    some (.inl { kind, line, tg := ctx.tg, lid := ctx.lid, rule := "", definite := false,
                 offset := q.off, bytes := n,
                 raw := some (write, !pa.high && a.isExact && a.bad.isNone) })

/-- The register shadows after an event's answer: the destination register gets `s`. -/
def setDst (ft : FT) (s : Shd) : FT :=
  let d := ft.g.t.pending
  if d == 0 then ft else { ft with sh := { ft.sh with regs := ft.sh.regs.setIfInBounds d (writeSh ft.sh.path s) } }

/-- Answer the thread's request here, not by the scheduler (an access out of bounds). -/
def answer (ft : FT) (v : Option Val) : FT := { ft with g := { ft.g with t := resume ft.g.t v } }

/-- The byte shadows after a call that writes memory (`llvm.memcpy/memmove/memset`,
`air.frexp`'s exponent, `air.sincos`'s cosine) with exact addresses and length on an untainted path, in bounds:
`Monitor.callWrites` (the source bytes' shadows, the value's: `Machine.memcpy`, `memset`,
`intrinsics._frexp`). `apply`: the call stopped at a shared access and has not run (`mstep` ran
`callWrites` on a call it executed). Else the run falls back: a tainted copy turns uninitialised
bytes into poison-like ones (`_COPY_TAINT`), a write through an inexact address taints the
line's may-write set; a poison-like memset value to device memory is reported. -/
def memWrites (ft : FT) (ins : PI) (args : Array Val) (ms : MemShs) (apply : Bool) :
    Except String MemShs := do
  let .ext name _ opnds := ins.op | return ms
  let mem := name.startsWith "llvm.memcpy" || name.startsWith "llvm.memmove"
  let set := name.startsWith "llvm.memset"
  let frexp := isFrexp name
  let sc := isSincos name
  if !(mem || set || frexp || sc) then return ms
  if args.any fun | .ptr _ q => (c.view q.alloc).isSome | _ => false then
    throw s!"{name} on a view of an MTLBuffer at line {ins.line}"
  let sa (i : Nat) : Sh := (shOf ft.sh.regs (opnds.getD i (.const unset))).summary
  let exact (i : Nat) : Bool := (sa i).isExact && (sa i).bad.isNone
  let addrs := if frexp || sc then [1] else if mem then [0, 1, 2] else [0, 2]
  -- (a tainted copy of thread memory: `taintCopy`; `llvm.memset` with non-poison address/length
  -- is handled soundly by `Monitor.callWrites` on both private and shared memory)
  if !(mem && !apply) && !(set && (sa 0).bad.isNone && (sa 2).bad.isNone) &&
      (ft.sh.path.high || !addrs.all exact) then
    throw s!"{name} on non-exact data at line {ins.line}"
  if (frexp || sc) && (sa 0).bad.isSome then
    throw s!"{name} of a poison-like value at line {ins.line}"
  let range (v : Option Val) : Option (Nat × Nat) := match v with
    | some (.ptr _ q) => if q.off ≥ 0 then some (q.alloc, q.off.toNat) else none
    | _ => none
  -- frexp: the exponent of scalar or vector floats, stored through the second operand
  let (dst, n) ← if frexp then
      match args[0]? with
      | some (Val.flt ..) => pure (range args[1]?, 4)
      | some (Val.vec xs) => pure (range args[1]?, xs.size * 4)
      | _ => throw s!"{name}: operands at line {ins.line}"
    else if sc then
      -- sincos: the cosine of scalar or vector floats, stored through the second operand
      match args[0]? with
      | some (Val.flt k _) => pure (range args[1]?, k.bits / 8)
      | some (Val.vec xs) => match xs[0]? with
        | some (Val.flt k _) => pure (range args[1]?, xs.size * (k.bits / 8))
        | _ => throw s!"{name}: operands at line {ins.line}"
      | _ => throw s!"{name}: operands at line {ins.line}"
    else pure (range args[0]?, (GroupEval.natArg args[2]?).getD 0)
  if mem then
    match range args[1]? with
    | some (a, o) => match ms.get? a with
      | some (cell, _) =>
        if !(o + n ≤ cell.size) then throw s!"{name} out of bounds at line {ins.line}"
      | none => throw s!"{name} from unknown memory at line {ins.line}"
    | none => throw s!"{name} source at line {ins.line}"
  match dst with
  | some (a, o) => match ms.get? a with
    | some (_, sp) =>
      if !(match ms.get? a with | some (cell, _) => o + n ≤ cell.size | none => false) then
        throw s!"{name} out of bounds at line {ins.line}"
      if set && (sa 1).bad.isSome && (sp == 1 || sp == 2) then
        throw s!"{name} of a poison-like value to device memory at line {ins.line}"
      if !apply then return ms
      match (c.mp.fns[ft.g.t.fn]?).getD none with
      | some mf => return (callWrites c.env mf ft.g.t.regs ft.sh.regs ft.sh.path name opnds ms).1
      | none => throw s!"{name} in a function without a CFG at line {ins.line}"
    | none => throw s!"{name} to unknown memory at line {ins.line}"
  | none => throw s!"{name} destination at line {ins.line}"

/-- Equal registers (`loops._state`: floats by their bits, pointers by address). -/
def valEq : Val → Val → Bool
  | .int _ a, .int _ b => a == b
  | .wide _ l1 h1, .wide _ l2 h2 => l1 == l2 && h1 == h2
  | .flt _ a, .flt _ b => a == b
  | .ptr _ p, .ptr _ q => p == q
  | .poison _, .poison _ | .undef _, .undef _ => true
  | .vec xs, .vec ys | .agg xs, .agg ys =>
    if h : xs.size = ys.size then
      xs.attach.zipIdx.all fun (⟨x, _⟩, i) =>
        if hi : i < ys.size then valEq x ys[i] else false
    else false
  | _, _ => false

/-- `loops._IMPURE`. -/
def impure : List String :=
  ["barrier", "fence", "simd", "quad", "atomic", "wg.", "texture", "sample", "read", "write",
   "get_", "tensor", "matrix", "printf", "trap", "imageblock", "intersect"]

/-- The allocation (key) a pointer of the proof reaches, and its address space (`loops._alloc`,
`_store`); `.error` for a null or raw address. -/
def proofKey (v : Val) : Except String (Nat × Nat) :=
  match v with
  | .ptr _ q =>
    if q.alloc == 0 then .error "an access of a null or raw address in the proof" else
    match c.shared.get? q.alloc with
    | some i => .ok (q.alloc, i.space)
    | none => .ok (q.alloc, 0)
  | _ => .error "a non-pointer address in the proof"

/-- The proof's check of `ins` before it runs (`loops._checks`): `none` when there is no proof. -/
def proofPre (t : Thread) (sh : Array Shd) (ins : PI) (p : Proof) : Except String (Option Proof) := do
  match ins.op with
  | .atomicrmw .. | .cmpxchg .. | .fence _ | .alloca .. | .sync .. | .call .. | .ret _ =>
    return none
  | .load _ a _ =>
    if c.volatile.contains ins.line then return none
    let (k, sp) ← proofKey c (fetch t.regs a)
    if sp == 0 then return some { p with loaded := p.loaded.insert k }
    if sp != 2 && p.wkeys.contains k then return none
    return some p
  | .store _ _ a _ =>
    let (k, sp) ← proofKey c (fetch t.regs a)
    return some (if sp == 0 then { p with stored := p.stored.insert k } else p)
  | .condbr x .. | .switch x .. => return if exactSh (shOf sh x) then some p else none
  | .ext name _ as =>
    -- `_pure_call`: math intrinsics without pointer operands
    let pure := (name.startsWith "air." || name.startsWith "llvm.") && !impure.any (hasSub name ·)
      && !as.any (fetch t.regs · matches .ptr ..)
    return if pure then some p else none
  | .fault _ => throw "a fault in the proof"
  | _ => return some p

/-- The proof after a step with outcome `o` (`loops._run`): the result's shadow must be exact, and
a jump to a block enters it (phi results exact) for Brent's cycle detection. -/
def proofPost (ins : PI) (o : Out Concrete.Priv Unit) (sh : Array Shd) (p : Proof) : Proof :=
  let no := { p with result := some none }
  match o with
  | .stop .. => { p with chk := ins.dst }
  | .next t' _ _ =>
    if ins.dst != 0 && !exactSh (sh.getD ins.dst .exact) then no else
    if !(ins.op matches .br .. || ins.op matches .condbr .. || ins.op matches .switch ..) then p else
    let phis := match c.mp.fns[t'.fn]? with
      | some (some mf) => (mf.info.phiDsts[mf.blockOf.getD t'.pc 0]?).getD #[]
      | _ => #[]
    if !phis.all fun r => exactSh (sh.getD (r + 1) .exact) then no else
    let line := (insAt c t').line
    let p := { p with steps := p.steps + (t'.steps - p.entry), entries := p.entries + 1,
                      lines := p.lines.insert line, entry := t'.steps }
    if t'.pc == p.snapPc && t'.regs.size == p.snap.size &&
        (List.range p.snap.size).all (fun i => valEq t'.regs[i]! p.snap[i]!) then
      if p.loaded.toList.any p.stored.contains then no else
      { p with result := some (some (p.lam, p.steps, (p.lines.toArray.qsort (· < ·)))) }
    else
    let p := if p.power == p.lam then
        { p with snapPc := t'.pc, snap := t'.regs, power := 2 * p.power, lam := 0, steps := 0,
                 loaded := {}, stored := {}, lines := ({} : Std.HashSet Nat).insert line }
      else p
    let p := { p with lam := p.lam + 1 }
    if p.entries ≥ maxEntries then no else p

/-- The proof starting where thread `t` entered a block past its step budget
(`Machine._nonterminating`, `prove_cycle`): none on a tainted path (`tsh`), in a called
function, after an out-of-bounds write, or when a write of the kernel has unknown roots. -/
def proofStart (t : Thread) (high oobw : Bool) : Except String Proof := do
  let line := (insAt c t).line
  let p : Proof := { line, steps0 := t.steps, wkeys := {}, snapPc := t.pc, snap := t.regs,
                     lines := ({} : Std.HashSet Nat).insert line, entry := t.steps }
  let some ws := c.written | return { p with result := some none }
  if high || !t.stack.isEmpty || oobw then return { p with result := some none }
  let mut wkeys : Std.HashSet Nat := {}
  for w in ws do
    match w with
    | .alloc a => wkeys := wkeys.insert a
    | .reg r => match fetch t.regs (.reg r) with
      | v@(.ptr _ q) =>
        -- a texture write changes the buffer backing the texture (`loops._wkey`)
        if let some k := Texture.handle? c.tex v then
          match (c.tex[k]?).bind (·.back) with
          | some (l, _, _) => wkeys := wkeys.insert l.alloc
          | none => throw "a write root at a texture no buffer backs"
          continue
        if q.alloc == 0 && q.off ≥ 2 ^ 32 then throw "a write root at a raw GPU address"
        wkeys := wkeys.insert q.alloc
      | _ => throw "a write root that is not a pointer"
  return { p with wkeys }

/-- Is `ins` a `memcpy`/`memmove` the interpreter copies as tainted (`Machine.memcpy`'s
`taint`: on a tainted path, or through an address or length that is not exact)? `callWrites`
covers the other ones. -/
def taintedCopy (ft : FT) (ins : PI) : Bool :=
  match ins.op with
  | .ext name _ opnds =>
    (name.startsWith "llvm.memcpy" || name.startsWith "llvm.memmove") &&
      (ft.sh.path.high || [0, 1, 2].any fun i =>
        let s := (shOf ft.sh.regs (opnds.getD i (.const unset))).summary
        !(s.isExact && s.bad.isNone))
  | _ => false

/-- The byte shadows after a tainted `memcpy`/`memmove` of thread memory (`taintedCopy`), from
`ms` before it (`Machine.memcpy`): a destination address or length that is not exact first taints
what the line may write, off a tainted path (`check_access`, `taint_line_writes`; the may-write
level with it); then the copied bytes are tainted (`_COPY_TAINT`): initialised ones unknown,
uninitialised ones a tainted `uninit` value of this line read where the copy reads, poison-like
ones tainted. `.error`: the run falls back (a poison-like address or length, stale bytes). -/
def taintCopy (ft : FT) (ins : PI) (ms : MemShs) : Except String (MemShs × UInt8) := do
  let .ext name _ opnds := ins.op | return (ms, 0)
  let regs := ft.g.t.regs
  let arg (i : Nat) : Opnd := opnds.getD i (.const unset)
  let sa (i : Nat) : Sh := (shOf ft.sh.regs (arg i)).summary
  if [0, 1, 2].any fun i => (sa i).bad.isSome then
    throw s!"{name} through a poison-like address or length at line {ins.line}"
  let exact (i : Nat) : Bool := (sa i).isExact
  let some mf := (c.mp.fns[ft.g.t.fn]?).getD none
    | throw s!"{name} in a function without a CFG at line {ins.line}"
  let (ms, l) := if ft.sh.path.high || (exact 0 && exact 2) then (ms, 0)
    else taintRoots c.env regs ft.sh.regs ms (opndRoots mf (arg 0))
  let ptr (i : Nat) : Option Ptr := match fetch regs (arg i) with
    | .ptr _ q => if q.off ≥ 0 then some q else none
    | _ => none
  let n ← match fetch regs (arg 2) with
    | .int _ v => pure v.toNat
    | _ => throw s!"{name} length at line {ins.line}"
  let (some q1, some q2) := (ptr 1, ptr 0) | throw s!"{name} addresses at line {ins.line}"
  let (some (src, _), some (dst, _)) := (ms.get? q1.alloc, ms.get? q2.alloc)
    | throw s!"{name} of unknown memory at line {ins.line}"
  let (o1, o2) := (q1.off.toNat, q2.off.toNat)
  if o1 + n > src.size || o2 + n > dst.size then throw s!"{name} out of bounds at line {ins.line}"
  let ub : Bad := { kind := .uninit, line := ins.line, taint := true, loc := some (q1.alloc, o1, n) }
  let mut d := dst
  for i in [0:n] do
    let x := src.byte (o1 + i)
    if x &&& fStale != 0 then throw s!"{name} of stale bytes at line {ins.line}"
    let (y, b) : UInt8 × Option Bad :=
      if x &&& fBad != 0 then (x, (src.bads.get? (o1 + i)).map ({ · with taint := true }))
      else if x &&& fInit == 0 then (fInit ||| fBad, some ub)
      else (x ||| fGen ||| fApx, none)
    let bads := match b with
      | some b => d.bads.insert (o2 + i) b
      | none => d.bads.erase (o2 + i)
    d := { d.setRange (o2 + i) (o2 + i + 1) 0 y with bads }
  return (ms.modify q2.alloc fun (_, sp) => (d, sp), l)

/-! ### `simdgroup_matrix` loads and stores of shared memory

Each lane accesses its two elements one after the other, each access checked as a scalar one
with the element size as alignment (`intrinsics._simdgroup_matrix`, `Machine.load_slow`,
`store_slow`); the address shadow joins the pointer's, the origin's and the stride's. -/

/-- The address shadow and the two element pointers of a `simdgroup_matrix` access whose
pointer is operand `pi` (`opnds` the operands, `args` their values). -/
def matAddrs (ft : FT) (esz : Nat) (opnds : Array Opnd) (args : Array Val) (pi : Nat) :
    Except String (Sh × Val × Val) := do
  let (d0, d1) ← match Group.matOffsets (ft.g.t.ctx.tidx % Group.SIMD) esz
      (args.extract (pi + 1) args.size) with
    | .ok d => pure d
    | .error f => throw (faultText f)
  -- (ptr, extent, stride, origin), or (ptr, elements_per_row, origin, transpose) whose stride
  -- comes from elements_per_row
  let hasTrans : Bool := match args[pi + 1]? with | some (.int ..) => true | _ => false
  let (sr, orr) := cond hasTrans (pi + 1, pi + 2) (pi + 2, pi + 3)
  let sa (i : Nat) : Sh := (shOf ft.sh.regs (opnds.getD i (.const unset))).summary
  let sh := CollSh.comb (CollSh.comb (sa pi) (sa orr)) (sa sr)
  let sh := cond hasTrans (CollSh.comb sh (sa (pi + 3))) sh
  let p := args.getD pi default
  pure (sh, GroupEval.offsetPtr p d0, GroupEval.offsetPtr p d1)

/-- One element of a `simdgroup_matrix` load: of type `ety` at `p`, through an address with
shadow `a` (as `fnext.load`): the findings, the element's shadow, and where it is read (none:
out of bounds, the value is zero). -/
def elemLoad (ft : FT) (a : Sh) (ety : Ty) (p : Val) (line : Nat) (ms : MemShs) (fs : Acc) :
    Except String (FT × Acc × Shd × Option Loc) := do
  let pa := ft.sh.path
  let n := c.cd.size ety
  let .ptr _ q := p | throw "load address"
  if nanLoad c.env.layout fs ety (c.home p) then throw s!"load of NaN bits at line {line}"
  if !c.shared.contains q.alloc || q.off.natAbs ≥ wildOff || (c.view q.alloc).isSome then
    throw s!"access of null, unknown or wild memory at line {line}"
  match sharedAcc c q n with
  | none =>
    let pre := match a.bad with
      | some b => if b.kind == Shadow.Kind.gepOob then #[] else match Finding.use? line pa a .address with
        | some x => #[x]
        | none => #[]
      | none => #[]
    let pre ← convAll c.annotated ft line pre
    let x ← accessFnd ft.g.t.ctx "oob-read" line pa a q n
    pure (ft, { fs with fs := fs.fs ++ pre.push x }, taintedSh, none)
  | some i =>
    let (out, taint) := addrUse false line pa a #[]
    let new ← convAll c.annotated ft line out (gep := gepOf a) (acc := some (q, n))
    let new := if n > 1 && (q.off.toNat + i.abase) % n != 0 then
        new.push (misFnd c.env.layout ft.g.t.ctx line pa a ety q.alloc q.off n i.abase n)
      else new
    let s : Shd := match ltree c.env.layout 64 ety 0, ms.get? q.alloc with
      | some lt, some (cell, _) => loadSh cell q.alloc q.off.toNat line lt
      | _, _ => .one { lvl := .both }
    let fs := if fs.rt then fs else { fs with rt := readsTainted ms q.alloc q.off n }
    let ft := { noteOrigin ft line s with rtaint := pa.high || taint }
    let l ← match GroupEval.locOf p with
      | .ok l => pure l
      | .error f => throw (faultText f)
    pure (ft, { fs with fs := fs.fs ++ new }, if taint then s.raise else s, some l)

/-- One element of a `simdgroup_matrix` store: value `v` with shadow `sv` of type `ety` at `p`,
through an address with shadow `a` computed from operand `aop` (as `fnext.store`): the byte
shadows, the findings, and where it is written with which bytes (none: out of bounds, dropped). -/
def elemStore (ft : FT) (a : Sh) (aop : Opnd) (ety : Ty) (v : Val) (sv : Shd) (p : Val)
    (line : Nat) (ms : MemShs) (fs : Acc) :
    Except String (MemShs × Acc × Option (List (Loc × ByteArray))) := do
  let pa := ft.sh.path
  let (ms, mw) := match (c.mp.fns[ft.g.t.fn]?).getD none with
    | some mf => addrTaint c.env mf ft.g.t.regs ft.sh.regs pa aop a ms
    | none => (taintEverything ms, 2)
  let fs := (nanStore fs v (c.home p)).stamp mw
  -- a write through a non-exact address (`fnext.go`'s may-write count)
  let fs := if exactSh (.one a) then fs else { fs with mw := fs.mw + 1 }
  let n := c.cd.size ety
  let .ptr _ q := p | throw "store address"
  if !c.shared.contains q.alloc || q.off.natAbs ≥ wildOff || (c.view q.alloc).isSome then
    throw s!"access of null, unknown or wild memory at line {line}"
  match sharedAcc c q n with
  | none =>
    let pre := match a.bad with
      | some b => if b.kind == Shadow.Kind.gepOob then #[] else match Finding.use? line pa a .address with
        | some x => #[x]
        | none => #[]
      | none => #[]
    let pre ← convAll c.annotated ft line pre
    let x ← accessFnd ft.g.t.ctx "oob-write" line pa a q n
    pure (ms, { fs with fs := fs.fs ++ pre.push x }, none)
  | some i =>
    if !c.inInit && i.space == 2 then
      let pre := match a.bad with
        | some b => if b.kind == Shadow.Kind.gepOob then #[] else match Finding.use? line pa a .address with
          | some x => #[x]
          | none => #[]
        | none => #[]
      let pre ← convAll c.annotated ft line pre
      let x ← constWriteFnd ft.g.t.ctx line pa a q n
      pure (ms, { fs with fs := fs.fs ++ pre.push x }, none)
    else
    let (out, taint) := addrUse true line pa a #[]
    let new ← convAll c.annotated ft line out (gep := gepOf a) (acc := some (q, n))
    let new := if n > 1 && (q.off.toNat + i.abase) % n != 0 then
        new.push (misFnd c.env.layout ft.g.t.ctx line pa a ety q.alloc q.off n i.abase n)
      else new
    let sv := if taint || pa.high then sv.raise else sv
    let some lt := ltree c.env.layout 64 ety 0 | throw s!"simdgroup_matrix element type at line {line}"
    -- a poison-like value stored to device or constant memory (`store_value`)
    let rep := if (i.space == 1 || i.space == 2) && sv.summary.bad.isSome then
        reportable (c.env.extent? q.alloc) i.space q.off n sv lt else none
    let (out, sv, note) := match rep with
      | some (s, unknown) =>
        let f := (Finding.use? line pa s .store).map fun (f : Monitor.Finding) =>
          if unknown then f.weaken else f
        ((match f with | some f => #[f] | none => #[]), Shd.one { lvl := .both },
         if unknown then "; SUSPECT: the destination tensor's extent is unknown, so the value may land in allocator slack only" else "")
      | none => (#[], sv, "")
    let new' ← convAll c.annotated ft line out (some q.alloc)
    let new := new ++ new'.map fun (f : Fnd) => { f with note }
    let ms := match ms.get? q.alloc with
      | some _ => ms.modify q.alloc fun (cell, sp) => (storeSh sv q.off.toNat cell lt, sp)
      | none => taintEverything ms
    let ss ← match GroupEval.locAt c.cd p n true >>= fun l => c.cd.enc ety v >>= GroupEval.storeOf l n with
      | .ok ss => pure ss
      | .error f => throw s!"{faultText f} at line {line}"
    pure (ms, { fs with fs := fs.fs ++ new }, some ss)

/-- Does the value hold a poison lane? -/
def hasPoison : Val → Bool
  | .poison _ => true
  | .vec es => es.any fun | .poison _ => true | _ => false
  | _ => false

/-- The interpreter's message of the poison an integer operation `op` with flags `fl` of width
`w` makes from `x` and `y` (`compile.make_int_scalar_fn`; a scalar `add` with `nsw` or only
`nuw` has its own closure, `make_int_binop_closure`). -/
def ovfMsg (op : BinOp) (fl : Flags) (w : Nat) (vec : Bool) (x y : UInt64) : String :=
  let (nsw, nuw) := (fl.contains "nsw", fl.contains "nuw")
  let (a, b, top) := (x.toNat, y.toNat, 2 ^ w)
  match op with
  | .add =>
    if !vec && nsw then "add nsw/nuw overflow"
    else if nuw && a + b ≥ top then "add nuw overflow" else "add nsw overflow"
  | .sub => if nuw && a < b then "sub nuw overflow" else "sub nsw overflow"
  | .mul => if nuw && a * b ≥ top then "mul nuw overflow" else "mul nsw overflow"
  | .shl =>
    if b ≥ w then s!"shl by {b} >= {w}"
    else if nuw && a * 2 ^ b ≥ top then "shl nuw overflow" else "shl nsw overflow"
  | .lshr => if b ≥ w then s!"lshr by {b} >= {w}" else "lshr exact lost bits"
  | .ashr => if b ≥ w then s!"ashr by {b} >= {w}" else "ashr exact lost bits"
  | .udiv => "udiv exact has remainder"
  | .sdiv => "sdiv exact has remainder"
  | _ => ""

/-- The value the interpreter computes where an instruction gives LLVM poison, and runs on with
(the monitor's shadow of it is poison-like all the same, `markNew`), with the message of each
poison lane (`Bad.msg`; "" for the others): the wrapped result of an `nsw`/`nuw`/`exact`
operation and 0 for an oversized shift (`compile.make_int_binop_closure`), the integer part modulo
`2^w` of an out-of-range `fptosi`/`fptoui` and 0 for NaN and infinities (`c_fptosi`),
`INT_MIN` for `llvm.abs` of `INT_MIN` and the width for `llvm.ctlz`/`cttz` of 0
(`intrinsics._bitop`). None for another instruction, or a poison operand. -/
def pyBits (ops : Ops Concrete.Priv) (regs : Array Val) (op : POp) (v : Val) :
    Option (Val × Array String) :=
  let lanes : Val → Array Val := fun | .vec es => es | x => #[x]
  let back (es : Array Val) : Val := match v with
    | .vec _ => .vec es
    | _ => es.getD 0 v
  -- lane by lane: `f w x` gives the interpreter's value and message of a poison lane of width
  -- `w` from the lanes `x` of the operands
  let byLane (xs : Array (Array Val)) (f : Nat → Array Val → Option (Val × String)) :
      Option (Val × Array String) := do
    let rs := lanes v
    if xs.any (·.size != rs.size) then none
    let out ← (List.range rs.size).toArray.mapM fun i => match rs[i]! with
      | .poison (.int w) => f w (xs.map (·[i]!))
      | .poison _ => none
      | r => some (r, "")
    return (back (out.map (·.1)), out.map (·.2))
  match op with
  | .ibin bop fl ty a b =>
    let (x, y) := (fetch regs a, fetch regs b)
    if hasPoison x || hasPoison y then none else
    match ops.ibin bop [] ty x y with
    | .ok r => byLane #[lanes x, lanes y, lanes r] fun w xs => match xs with
      | #[.int _ p, .int _ q, r] =>
        some (match r with | .poison _ => .int w 0 | r => r, ovfMsg bop fl w (v matches .vec _) p q)
      | _ => none
    | .error _ => none
  | .cast co _ _ _ a _ =>
    if !(co == .fptosi || co == .fptoui) then none else
    byLane #[lanes (fetch regs a)] fun w xs => match xs with
      | #[.flt k x] =>
        some (.int w ((AIRLean.Sem.Float.truncI k x).elim 0 (AIRLean.Sem.Float.intBits w)),
          if co == .fptosi then "fptosi out of range" else "fptoui out of range")
      | _ => none
  | .ext name _ as =>
    let x := lanes ((as[0]?.map (fetch regs)).getD v)
    if name.startsWith "llvm.abs." then byLane #[x] fun _ xs => match xs with
      | #[.int w b] => some (.int w b, "llvm.abs of INT_MIN")
      | _ => none
    else if name.startsWith "llvm.ctlz." || name.startsWith "llvm.cttz." then
      byLane #[x] fun _ xs => match xs with
        | #[.int w _] => some (.int w w.toUInt64,
            if name.startsWith "llvm.ctlz." then "ctlz(0) is poison" else "cttz(0) is poison")
        | _ => none
    else none
  | _ => none

/-- The poison-like values instruction `line` made in shadow `s` take the messages `msgs` (by
lane): `Bad.loc` holds the message's index in `tab` (an `overflow` value's `loc` is not a
place). -/
def tagOvf (line : Nat) (msgs : Array String) (tab : Array String) (s : Shd) :
    Shd × Array String :=
  let one (tab : Array String) (x : Sh) (m : String) : Sh × Array String :=
    match x.bad with
    | some b =>
      if b.kind != .overflow || b.line != line || b.loc.isSome || m.isEmpty then (x, tab) else
      let (i, tab) := match tab.idxOf? m with
        | some i => (i, tab)
        | none => (tab.size, tab.push m)
      ({ x with bad := some { b with loc := some (i, 0, 0) } }, tab)
    | none => (x, tab)
  match s with
  | .one x => let (x, tab) := one tab x (msgs.getD 0 ""); (.one x, tab)
  | .many xs =>
    let (ys, tab) := (List.range xs.size).foldl (fun (ys, tab) i =>
      match xs[i]! with
      | .one x => let (y, tab) := one tab x (msgs.getD i ""); (ys.push (.one y), tab)
      | y => (ys.push y, tab)) (#[], tab)
    (.many ys, tab)

/-- Freed `alloca`s the interpreter keeps dead before reusing their ids
(`machine.REUSE_AFTER`). -/
def reuseAfter : Nat := 64

/-- Did a jump take the thread past its spin budget `cap` (`run_thread`'s `steps > limit` at a
`CBlock`)? -/
def spunOut (cap : Option Nat) (op : POp) (o : Out Concrete.Priv Unit) : Bool :=
  match cap, op, o with
  | some n, .br .., .next t _ _ | some n, .condbr .., .next t _ _ | some n, .switch .., .next t _ _ =>
    t.steps > n
  | _, _, _ => false

def fail (why : String) (ms : MemShs) (fs : Acc) : Res :=
  ⟨.fault (.unsupported why) 0 default, ms, fs, default⟩

/-! ### Tensor operations (`Sem.Tensor`)

A tensor operation runs whole when its thread is picked (`Machine.run_thread` does not yield
inside one): the thread asks for a fence with `FT.tens`, and `act` runs the call against shared
memory (`tensorStep`). A `run` is a collective of its execution scope (`tensorops._collective`):
the lanes wait at its site, and `runTg` runs it once every SIMD group that can fire does
(`tensorFire`). What the interpreter stops at (`StopDispatch`) stops the run with its reason
(`Run.stopped`); the rest of what `Sem.Tensor` does not model falls back. -/

/-- A fault text that is the interpreter's stop with this reason (`act`; a call of a function
outside the kernel's AIR, `faulted`). -/
def stopMark : String := "interpreter stop: "

/-- The interpreter's reason for stopping at a call of `name`, a function outside the kernel's
AIR (`intrinsics._unsupported`; `air_ref.ast.INDIRECT_CALLEE`, tests/tables_ref.py `STOP`). -/
def outsideCall (name : String) : String :=
  if name == "airlean.indirect_call" then
    "indirect call (a function pointer the recording does not resolve)"
  else if name == "airlean.function_table_entry_not_set" then
    "a visible function table entry the recording has not set, or an index outside the table"
  else
    s!"external function {name}, defined outside the kernel's AIR (a dynamic library or a linked function the recorder did not record)"

/-- A callee no evaluator models: not an intrinsic (`intrinsics._make`) nor a tensor operation. -/
def isOutside (name : String) : Bool :=
  !name.startsWith "air." && !name.startsWith "llvm." && !name.startsWith "__tensorops_impl_" &&
    !name.startsWith "___metal_frexp_"

/-- The scheduling key of the call at the thread's pc (`Eval.prioOf`, as `Eval.prepare` gives
collectives). -/
def prioAt (t : Thread) (line : Nat) : Option Nat :=
  match c.mp.fns[t.fn]? with
  | some (some mf) =>
    let rpo := Eval.rpoOf (mf.info.graph.map (·.toList))
    some (Eval.prioOf (rpo.getD (mf.blockOf.getD t.pc 0) 0) line)
  | _ => none

/-- `ft` reached tensor operation `ins` (`go`). A `run` checks its launch scope on arrival and
waits at its site (`_collective`); another call waits for its turn. -/
def tensorGo (ft : FT) (ins : PI) (ms : MemShs) (fs : Acc) : Res :=
  let t := ft.g.t
  match ins.op with
  | .ext name _ opnds =>
  let line := ins.line
  if ft.sh.path.high then fail s!"a tensor operation on a tainted path at line {line}" ms fs else
  if opnds.any (fun o => (shOf ft.sh.regs o).summary.bad.isSome) then
    fail s!"a poison-like tensor operand at line {line}" ms fs else
  let conv := name.startsWith (Tensor.CONV ++ "run_")
  if !conv && !name.startsWith (Tensor.MM ++ "run") then
    ⟨.fence 0 .monotonic 0 { ft with tens := true }, ms, fs, ft⟩
  else
  let stopY (why : String) (fs : Acc) : Res :=
    ⟨.fault (.unsupported (stopMark ++ why)) line ft, ms, fs, ft⟩
  let ctx := t.ctx
  let tpt := [ctx.dispatchTsz.x, ctx.dispatchTsz.y, ctx.dispatchTsz.z]
  let ntg := ctx.dispatchTsz.x * ctx.dispatchTsz.y * ctx.dispatchTsz.z
  let sgs := (ntg + Tensor.SIMD - 1) / Tensor.SIMD
  -- the scope's thread count (penultimate for convolution2d and matmul2d `_v3`, else last)
  let (n, nsh) := match Tensor.runScopeArg? name opnds with
    | some o => (match fetch t.regs o with
      | .int _ b => b.toNat
      | _ => 0, (shOf ft.sh.regs o).summary)
    | none => (0, {})
  let model := if conv then (Tensor.convRun? name opnds.size).isSome
    else (Tensor.runSlots name opnds.size).isSome
  if n > Tensor.SIMD && n % Tensor.SIMD == 0 && n / Tensor.SIMD != sgs then
    let f : Fnd := { kind := "launch-limit", line, tg := ctx.tg, lid := ctx.lid,
                     rule := "tensor-op-scope", definite := !Tensor.isSet nsh,
                     sizes := [n / Tensor.SIMD, sgs] ++ tpt }
    stopY s!"tensor operation: {name} in a threadgroup that does not match its scope (line {line})"
      { fs with fs := fs.fs.push f }
  else if !model then
    stopY s!"intrinsic {name} (line {line})" fs
  else if n == 0 || n % Tensor.SIMD != 0 || ntg % Tensor.SIMD != 0 ||
      (n > Tensor.SIMD && ctx.tsz.x * ctx.tsz.y * ctx.tsz.z != n) || (conv && n != ntg) then
    stopY s!"tensor operation: run with a scope of {n} threads in a threadgroup of {ntg} (line {line})" fs
  else match prioAt c t line with
    | none => fail s!"a tensor run outside a function's CFG at line {line}" ms fs
    | some prio =>
      -- the call's step counts on arrival (`run_thread` before the yield)
      let s := { ft with tens := true, g := { ft.g with t := { t with steps := t.steps + 1 } } }
      ⟨.coll line prio { kind := .sync } #[] s (fun s _ => s), ms, fs, ft⟩
  | _ => fail "tensor operation" ms fs

def fnextRequest (nextF : FT → MemShs → Acc → Res) (ft : FT) (e : ThreadEvent) (ms : MemShs) (fs : Acc) : Res :=
  match GroupEval.request (M := Mem) c.ops c.cd ft.g e with
  | .inr th => nextF { ft with g := th } ms fs
  | .inl (.coll site prio co args s k) =>
    -- a collective's answer (its shadow: `fireColl`); an uncomputed result stops the run
    let k' := fun (ft : FT) (out : Out) =>
      let f : Fault := .unsupported s!"collective at line {site} not computed"
      if out.approx then cont' ft fun g => { k g out with stage := .fail f site }
      else cont' ft fun g => k g out
    ⟨.coll site prio co args (cont ft s) k', ms, fs, ft⟩
  | .inl y => ⟨lift ft y, ms, fs, ft⟩

def fnextFaulted (go : FT → MemShs → Acc → Res) (ft : FT) (ins : PI) (f : Fault) (line : Nat) (acc divs : Array Monitor.Finding)
    (ms : MemShs) (fs : Acc) : Res :=
  match f, ins.op with
  | .oob id off n size w, .load .. | .oob id off n size w, .store .. =>
    -- out of bounds of a live `alloca` of this thread (`check_access`): a load gives zero,
    -- tainted, a store is dropped. The fault names the program's id (`Priv.fault`).
    match ft.allocas.get? id, acc[0]? with
    | some al, some a =>
      if acc.size != 1 then fail s!"access findings at line {line}" ms fs
      else if off.natAbs ≥ wildOff then fail s!"wild access at line {line}" ms fs
      else
        let x : Fnd := { kind := if w then "oob-write" else "oob-read", line, tg := ft.g.t.ctx.tg,
                         lid := ft.g.t.ctx.lid, rule := "out-of-bounds", alloc := some id,
                         offset := off, bytes := n, allocaLine := some al, allocaSize := size,
                         definite := a.tier == .definite,
                         gepLine := match a.basis with
                           | .access _ s => (gepOf s).getD 0
                           | _ => 0,
                         approx := match a.basis with
                           | .access _ s => s.bad.isNone && s.lvl == .apx
                           | _ => false }
        let fs := { fs with fs := fs.fs.push x }
        if w then go (skip ft ins none .exact) ms fs
        else match c.zero (match ins.op with | .load ty .. => ty | _ => .void) with
          | .ok z => go (skip ft ins (some z) taintedSh) ms fs
          | .error _ => fail "zero value" ms fs
    | _, _ => fail s!"stopped at a fault (line {line}): {faultText f}" ms fs
  | .divByZero, .ibin _ _ (.int w) a b | .divOverflow, .ibin _ _ (.int w) a b =>
    -- the interpreter taints the finding by the dividend too (`report_div`); a vector goes on
    -- lane by lane there
    if !(fetch ft.g.t.regs a matches .int .. || fetch ft.g.t.regs a matches .wide ..) then fail s!"vector division by zero at line {line}" ms fs else
    let j := (shOf ft.sh.regs a).summary.join (shOf ft.sh.regs b).summary
    let exact := j.isExact && !((j.bad.map (·.taint)).getD false)
    match convAll c.annotated ft line divs with
    | .error why => fail why ms fs
    | .ok xs =>
      let fs := { fs with fs := fs.fs ++ xs.map fun x => { x with definite := x.definite && exact } }
      let r := match f, ins.op, fetch ft.g.t.regs a with
        | .divOverflow, .ibin .sdiv .., x => x
        | _, _, _ => if okWide w then .wide w 0 0 else .int w 0
      go (skip ft ins (some r) taintedSh) ms fs
  | .dead id w, .load ty a _ | .dead id w, .store ty _ a _ =>
    -- an access of an `alloca` after its `llvm.lifetime.end` (`check_access`, rule
    -- dead-object): a load gives zero, tainted, a store is dropped. One after its function
    -- returned is renamed (`free_alloca`); the interpreter reuses its id once more than
    -- `reuseAfter` are free: then the run falls back.
    let t := ft.g.t
    let mine := t.allocs ++ t.stack.foldr (fun fr l => fr.allocs ++ l) []
    let ret := !mine.any (fun | .ptr _ p => p.alloc == id | _ => false)
    let s := (shOf ft.sh.regs a).summary
    match ft.allocas.get? id, fetch t.regs a with
    | some al, .ptr 0 q =>
      if acc.size != 1 || !(s.isExact && s.bad.isNone) || q.off.natAbs ≥ wildOff
          || (ret && fs.frees > reuseAfter) then
        fail s!"stopped at a fault (line {line}): {faultText f}" ms fs
      else
        let pm := ft.g.pm
        let x : Fnd := { kind := if w then "oob-write" else "oob-read", line, tg := t.ctx.tg,
                         lid := t.ctx.lid, rule := "dead-object", alloc := some id,
                         offset := q.off, bytes := c.cd.size ty, allocaLine := some al,
                         allocaSize := ((pm.mem.get? (id - pm.base + firstId)).map (·.size)).getD 0,
                         definite := acc.all (·.tier == .definite), afterReturn := ret }
        let fs := { fs with fs := fs.fs.push x }
        if w then go (skip ft ins none .exact) ms fs
        else match c.zero ty with
          | .ok z => go (skip ft ins (some z) taintedSh) ms fs
          | .error _ => fail "zero value" ms fs
    | _, _ => fail s!"stopped at a fault (line {line}): {faultText f}" ms fs
  | .unreachable, _ => ⟨.done ft, ms, fs, ft⟩
  | .nullDeref false, .ext name _ args =>
    if name == "airlean.function_table_entry_not_set" then
      let x : Fnd := { kind := "oob-read", line, tg := ft.g.t.ctx.tg, lid := ft.g.t.ctx.lid,
                       rule := "null-access", alloc := some 0, offset := 0, bytes := 8,
                       definite := !ft.sh.path.high }
      ⟨.done ft, ms, { fs with fs := fs.fs.push x }, ft⟩
    else if name == "airlean.indirect_call" then
      let a := (shOf ft.sh.regs (args.getD 0 (.const unset))).summary
      let x : Fnd := { kind := "oob-read", line, tg := ft.g.t.ctx.tg, lid := ft.g.t.ctx.lid,
                       rule := "null-access", alloc := some 0, offset := 0, bytes := 8,
                       definite := !ft.sh.path.high && a.isExact && a.bad.isNone,
                       approx := a.bad.isNone && a.lvl == .apx }
      ⟨.done ft, ms, { fs with fs := fs.fs.push x }, ft⟩
    else fail s!"stopped at a fault (line {line}): {faultText f}" ms fs
  | .poisonUse w, .ext _ _ args =>
    if w == "overlapping llvm.memcpy" then
      let sa (i : Nat) : Sh := (shOf ft.sh.regs (args.getD i (.const unset))).summary
      let x := memcpyOverlapFnd ft.g.t.ctx line ft.sh.path (sa 0) (sa 1) (sa 2)
      go (skip ft ins none .exact) ms { fs with fs := fs.fs.push x }
    else fail s!"stopped at a fault (line {line}): {faultText f}" ms fs
  | .unsupported w, .load ty a _ =>
    if w == "partially overwritten pointer" then
      match fetch ft.g.t.regs a with
      | .ptr 0 q =>
        match ft.g.pm.loc q with
        | .ok q' =>
          let n := c.cd.size ty
          match ft.g.pm.mem.access q' n false with
          | .ok (k, o) =>
            match readLeaf (c.env.layout.resolve ty) ft.g.pm.mem.allocs[k]!.data o with
            | .ok v => go (skip ft ins (some v) taintedSh) ms fs
            | .error _ => fail s!"stopped at a fault (line {line}): {faultText f}" ms fs
          | .error _ => fail s!"stopped at a fault (line {line}): {faultText f}" ms fs
        | .error _ => fail s!"stopped at a fault (line {line}): {faultText f}" ms fs
      | _ => fail s!"stopped at a fault (line {line}): {faultText f}" ms fs
    else fail s!"stopped at a fault (line {line}): {faultText f}" ms fs
  | .unsupported w, .ext name _ _ =>
    if w == "air.discard_fragment" && Render.isDiscardFragment name then ⟨.done ft, ms, fs, ft⟩
    -- a call of a function outside the kernel's AIR, which no evaluator models: the
    -- interpreter stops the launch there with its reason, keeping its findings
    -- (`intrinsics._unsupported`)
    else if w == s!"call of @{name}" && isOutside name then
      ⟨.fault (.unsupported (stopMark ++ s!"{outsideCall name} (line {line})")) line ft, ms, fs, ft⟩
    else fail s!"stopped at a fault (line {line}): {faultText f}" ms fs
  | _, _ => fail s!"stopped at a fault (line {line}): {faultText f}" ms fs

def fnextLoad (nextF go : FT → MemShs → Acc → Res) (ft : FT) (ins : PI) (ty : Ty) (ptr : Val) (al : Option Nat) (line : Nat) (ms : MemShs)
    (fs : Acc) : Res :=
  let pa := ft.sh.path
  let a := match ins.op with
    | .load _ x _ => (shOf ft.sh.regs x).summary
    | _ => { lvl := .both }
  let n := c.cd.size ty
  match ptr with
  | .int .. | .wide .. | .flt .. | .poison _ | .undef _ | .vec _ | .agg _ => fail "load address" ms fs
  | .ptr as q =>
  let (q, raw) := match rawAcc c ft.g.t.ctx false line pa a q n with
    | some (.inr q') => (q', none)
    | some (.inl x) => (q, some x)
    | none => (q, none)
  if let some x := raw then
    match c.zero ty with
    | .ok z => go (answer (setDst ft taintedSh) (some z)) ms ({ fs with fs := fs.fs.push x })
    | .error _ => fail "zero value" ms fs
  else
  let nl := nanLoad c.env.layout fs ty (c.home ptr)
  if let some x := nullFnd? ft.g.t.ctx "oob-read" line pa a q n then
    let x := unboundFnd c ft.g.t.fn (match ins.op with | .load _ o _ => some o | _ => none) x
    match c.zero ty with
    | .ok z => go (answer (setDst ft taintedSh) (some z)) ms ({ fs with fs := fs.fs.push x })
    | .error _ => fail "zero value" ms fs
  else
  -- an offset of 2^39 or more leaves the interpreter's window of the allocation (`state.WILD`)
  if !c.shared.contains q.alloc || q.off.natAbs ≥ wildOff then
    fail s!"access of null, unknown or wild memory at line {line}" ms fs else
  match sharedAcc c q n with
  | none =>
    let pre := match a.bad with
      | some b => if b.kind == Shadow.Kind.gepOob then #[] else match Finding.use? line pa a .address with
        | some x => #[x]
        | none => #[]
      | none => #[]
    match convAll c.annotated ft line pre, accessFnd ft.g.t.ctx "oob-read" line pa a q n with
    | .error why, _ | _, .error why => fail why ms fs
    | .ok pre, .ok x =>
      let new := pre.push x
      match c.zero ty with
      | .ok z => go (answer (setDst ft taintedSh) (some z)) ms ({ fs with fs := fs.fs ++ new })
      | .error _ => fail "zero value" ms fs
  | some i =>
    let (out, taint) := addrUse false line pa a #[]
    match convAll c.annotated ft line out (gep := gepOf a) (acc := some (q, n)) with
    | .error why => fail why ms fs
    | .ok new =>
    -- stage D's merged-load model (`DiffExec.roundShift`)
    let (q, fs) := match c.dx, al with
      | some dx, some al =>
        let elem := ((ltree c.env.layout 64 ty 0).map maxLeaf).getD n
        let (sh, p) := DiffExec.roundShift dx fs.dx (a.isExact && a.bad.isNone) q.off i.abase n i.size elem al
        ({ q with off := q.off - sh }, { fs with dx := p })
      | _, _ => (q, fs)
    let new := match al with
      | some al => if al > 1 && (q.off.toNat + i.abase) % al != 0 then
          new.push (misFnd c.env.layout ft.g.t.ctx line pa a ty q.alloc q.off n i.abase al)
        else new
      | none => new
    -- a view reads the bytes of its holder (`Cfg.view`)
    let via := (c.view q.alloc).map fun (h, at_) => (q.alloc, h, at_)
    let q := c.viewOf q
    let ft := { ft with via }
    let s : Shd := match ltree c.env.layout 64 ty 0, ms.get? q.alloc with
      | some lt, some (cell, _) => loadSh cell q.alloc q.off.toNat line lt
      | _, _ => .one { lvl := .both }
    let fs := if fs.rt then fs else { fs with rt := readsTainted ms q.alloc q.off n }
    let ft := noteOrigin ft line s
    let s := if taint then s.raise else s
    fnextRequest c nextF (setDst { ft with rtaint := pa.high || taint, plain := true,
                                           nanLd := if nl then some ty else none } s)
      (.load ty (.ptr as q) al line) ms ({ fs with fs := fs.fs ++ new })

def fnextStore (nextF go : FT → MemShs → Acc → Res) (ft : FT) (ins : PI) (ty : Ty) (v ptr : Val) (al : Option Nat) (line : Nat) (ms : MemShs)
    (fs : Acc) (mf? : Option MFn) : Res :=
  let pa := ft.sh.path
  let (vo, po) := match ins.op with
    | .store _ x p _ => (x, p)
    | _ => (Opnd.const unset, Opnd.const unset)
  let a := (shOf ft.sh.regs po).summary
  let (ms, mw) := match mf? with
    | some mf => addrTaint c.env mf ft.g.t.regs ft.sh.regs pa po a ms
    | none => (taintEverything ms, 2)
  let fs := (nanStore fs v (c.home ptr)).stamp mw
  let fs := if exactSh (.one a) || fs.lvl == 0 then fs else { fs with mw := fs.mw + 1 }
  let n := c.cd.size ty
  match ptr with
  | .int .. | .wide .. | .flt .. | .poison _ | .undef _ | .vec _ | .agg _ => fail "store address" ms fs
  | .ptr as q =>
  let (q, raw) := match rawAcc c ft.g.t.ctx true line pa a q n with
    | some (.inr q') => (q', none)
    | some (.inl x) => (q, some x)
    | none => (q, none)
  if let some x := raw then go (answer ft none) ms ({ fs with fs := fs.fs.push x }) else
  if let some x := nullFnd? ft.g.t.ctx "oob-write" line pa a q n then
    let x := unboundFnd c ft.g.t.fn (match ins.op with | .store .. => some po | _ => none) x
    go (answer ft none) ms ({ fs with fs := fs.fs.push x })
  else
  -- an offset of 2^39 or more leaves the interpreter's window of the allocation (`state.WILD`)
  if !c.shared.contains q.alloc || q.off.natAbs ≥ wildOff then
    fail s!"access of null, unknown or wild memory at line {line}" ms fs else
  match sharedAcc c q n with
  | none =>
    let pre := match a.bad with
      | some b => if b.kind == Shadow.Kind.gepOob then #[] else match Finding.use? line pa a .address with
        | some x => #[x]
        | none => #[]
      | none => #[]
    match convAll c.annotated ft line pre, accessFnd ft.g.t.ctx "oob-write" line pa a q n with
    | .error why, _ | _, .error why => fail why ms fs
    | .ok pre, .ok x =>
      let new := pre.push x
      go (answer ft none) ms ({ fs with fs := fs.fs ++ new })
  | some i =>
    if !c.inInit && i.space == 2 then
      let pre := match a.bad with
        | some b => if b.kind == Shadow.Kind.gepOob then #[] else match Finding.use? line pa a .address with
          | some x => #[x]
          | none => #[]
        | none => #[]
      match convAll c.annotated ft line pre, constWriteFnd ft.g.t.ctx line pa a q n with
      | .error why, _ | _, .error why => fail why ms fs
      | .ok pre, .ok x =>
        let new := pre.push x
        go (answer ft none) ms ({ fs with fs := fs.fs ++ new })
    else
    let (out, taint) := addrUse true line pa a #[]
    match convAll c.annotated ft line out (gep := gepOf a) (acc := some (q, n)) with
    | .error why => fail why ms fs
    | .ok new =>
    let new := match al with
      | some al => if al > 1 && (q.off.toNat + i.abase) % al != 0 then
          new.push (misFnd c.env.layout ft.g.t.ctx line pa a ty q.alloc q.off n i.abase al)
        else new
      | none => new
    let sv := shOf ft.sh.regs vo
    let sv := if taint || pa.high then sv.raise else sv
    let lt? := ltree c.env.layout 64 ty 0
    -- a poison-like value stored to device or constant memory (`store_value`): stale bytes
    -- count where they land in a tensor's storage or where its extent is unknown
    let rep := match lt? with
      | some lt => if (i.space == 1 || i.space == 2) && sv.summary.bad.isSome then
          reportable (c.env.extent? q.alloc) i.space q.off n sv lt else none
      | none => if (i.space == 1 || i.space == 2) && sv.summary.bad.isSome then
          some (sv.summary, sv.summary.bad.any fun (b : Bad) => b.kind == Kind.stale) else none
    let (out, sv, note) := match rep with
      | some (s, unknown) =>
        let f := (Finding.use? line pa s .store).map fun (f : Monitor.Finding) =>
          if unknown then f.weaken else f
        ((match f with | some f => #[f] | none => #[]), Shd.one { lvl := .both },
         if unknown then "; SUSPECT: the destination tensor's extent is unknown, so the value may land in allocator slack only" else "")
      | none => (#[], sv, "")
    match convAll c.annotated ft line out (some q.alloc) with
    | .error why => fail why ms fs
    | .ok new' =>
    let new := new ++ new'.map fun (f : Fnd) => { f with note }
    -- a view writes the bytes of its holder (`Cfg.view`)
    let via := (c.view q.alloc).map fun (h, at_) => (q.alloc, h, at_)
    let q := c.viewOf q
    let ms := match lt?, ms.get? q.alloc with
      | some lt, some _ => ms.modify q.alloc fun (cell, sp) => (storeSh sv q.off.toNat cell lt, sp)
      | _, _ => taintEverything ms
    fnextRequest c nextF { ft with via, rtaint := pa.high || taint, plain := false } (.store ty v (.ptr as q) al line) ms
      ({ fs with fs := fs.fs ++ new })

def fnextAtomic (nextF go : FT → MemShs → Acc → Res) (ft : FT) (ins : PI) (op : AtomicOp) (ty : Ty) (ptr : Val) (vals : Array Val) (line : Nat)
    (ms : MemShs) (fs : Acc) : Res :=
  let regs := ft.sh.regs
  let pa := ft.sh.path
  let airOp := match op with
    | .air name =>
      if GroupEval.isCoherentLoad name then "load"
      else if GroupEval.isCoherentStore name then "store"
      else (name.splitOn ".")[3]?.getD ""
    | _ => ""
  let isCoh := match op with
    | .air name => GroupEval.isCoherentLoad name || GroupEval.isCoherentStore name
    | _ => false
  let cohScope := match op with
    | .air name => GroupEval.coherentScope name
    | _ => 2
  -- the address, the value stored (the new one of a compare-exchange), the value compared,
  -- the address of the expected value (`air.atomic` compare-exchange)
  let none' : Option Opnd := none
  let (pO, vO, cO, eO) := match ins.op with
    | .atomicrmw _ _ _ p v => (p, some v, none', none')
    | .cmpxchg _ _ _ _ p a b => (p, some b, some a, none')
    | .sync k _ as _ =>
      let cohSt := match k with | .atomic name => GroupEval.isCoherentStore name | _ => false
      if cohSt then (as.getD 1 (.const unset), as[0]?, none', none')
      else match airOp with
        | "load" => (as.getD 0 (.const unset), none', none', none')
        | "cmpxchg" => (as.getD 0 (.const unset), as[2]?, none', as[1]?)
        | _ => (as.getD 0 (.const unset), as[1]?, none', none')
    | _ => (.const unset, none', none', none')
  let sh (o : Option Opnd) : Sh := (o.map fun o => (shOf regs o).summary).getD {}
  -- a non-exact address taints the access and what it may write (`check_access`,
  -- `taint_line_writes`); a poison-like one other than `gep-oob` is not modelled
  let a := sh (some pO)
  let gepOob := match a.bad with
    | some b => b.kind == Shadow.Kind.gepOob
    | none => false
  if (a.bad.isSome && !gepOob) || !exactSh (.one (sh eO)) then
    fail s!"atomic through a poison-like or non-exact address at line {line}" ms fs else
  let writes := airOp != "load"
  let (ms, fs) := if !writes || exactSh (.one a) then (ms, fs) else
    let (ms, mw) := match (c.mp.fns[ft.g.t.fn]?).getD none with
      | some mf => addrTaint c.env mf ft.g.t.regs regs pa pO a ms
      | none => (taintEverything ms, 2)
    (ms, { fs with mw := fs.mw + 1 }.stamp mw)
  -- an address that left its object and came back is reported (`gep-roundtrip`) and taints
  let (aout, ataint) := addrUse writes line pa a #[]
  let taint := pa.high || ataint
  let (sv, sc) := (sh vO, sh cO)
  -- a poison-like operand: the evaluator has no value for it
  if sv.bad.isSome || sc.bad.isSome then fail s!"atomic on a poison-like value at line {line}" ms fs else
  let width (v : Option Val) : Nat := match v with
    | some (.int w _) => w
    | some (.flt k _) => k.bits
    | _ => 0
  let cohTy : Option Ty := match op with
    | .air name =>
      if GroupEval.isCoherentLoad name then some ty
      else if GroupEval.isCoherentStore name then GroupEval.valTyOf (vals[0]?.getD default)
      else match GroupEval.vecAtomicTy? ((name.splitOn ".").getLastD "") with
        | some (vn, ety) => some (.vec vn ety)
        | none => none
    | _ => none
  let fk : Option FKind := match cohTy, op, ty with
    | some (.float k), _, _ => some k
    | some _, _, _ => none
    | none, .rmw .., .float k => some k
    | none, .cmpxchg .., _ => match (vals[0]? : Option Val) with | some (.flt k _) => some k | _ => none
    | none, .air name, _ => GroupEval.fkindOf ((name.splitOn ".").getLastD "")
    | _, _, _ => none
  let w := match cohTy, op with
    | some ct, _ => c.cd.size ct * 8
    | none, .rmw .. => match ty with
      | .int w => w
      | .float k => k.bits
      | _ => 0
    | none, .cmpxchg .. => width vals[0]?
    | none, .air name => match fk with
      | some k => k.bits
      | none => (((name.splitOn ".").getLastD "").drop 1).toString.toNat?.getD 0
  let n := w / 8
  let leaf : LTree := (cohTy.bind fun ct => ltree c.env.layout 64 ct 0).getD (.leaf 0 n fk.isNone)
  match ptr with
  | .int .. | .wide .. | .flt .. | .poison _ | .undef _ | .vec _ | .agg _ => fail "atomic address" ms fs
  | .ptr _ q =>
  let ret : Option Ty := match ins.op with
    | .atomicrmw _ _ ty _ _ => some ty
    | .cmpxchg _ _ _ ty _ _ _ => some ty
    | .sync _ ret _ _ => some ret
    | _ => none
  if (c.view q.alloc).isSome then fail s!"atomic on a view of an MTLBuffer at line {line}" ms fs else
  match sharedAcc c q (max n 1), ms.get? q.alloc with
  | none, some _ =>
    -- out of bounds (`check_access` in `atomic_access`): no access, the result zero and
    -- tainted. An integer add still notes its address for the two-word emulation
    -- (`note_add32`): the next add pairs with it only if it is 4 bytes on in the
    -- interpreter's flat memory, where an address past an allocation may be in the next one;
    -- the finder forgets it, which can only miss a SUSPECT `atomic64-emulation`.
    let add32 := n == 4 && fk.isNone && match op with
      | .air name => airOp == "add" && (name.splitOn ".")[2]? == some "global"
      | _ => false
    let ft := if add32 then { ft with lastAdd := none } else ft
    match ret, eO, accessFnd ft.g.t.ctx (if writes then "oob-write" else "oob-read") line pa a q n with
    | some rt, none, .ok x =>
      let fs := { fs with fs := fs.fs.push x }
      if rt matches .void then go (answer ft none) ms fs
      else match c.zero rt with
        | .ok z => go (answer (setDst ft taintedSh) (some z)) ms fs
        | .error _ => fail "zero value" ms fs
    | some rt@(.int _), some _, .ok x | some rt@(.float _), some _, .ok x =>
      -- an `air.atomic` compare-exchange: the old value (zero, tainted) differs from an
      -- expected value in thread memory unless that is zero; then it is written back there
      -- (`intrinsics` cmpxchg, `store_slow`)
      match vals[0]?, c.zero rt with
      | some (Val.ptr 0 e), .ok z =>
        match ms.get? e.alloc, c.ops.load ft.g.pm rt (.ptr 0 e) none with
        | some (ec, _), .ok ev =>
          let okExp := (ft.g.pm.base ≤ e.alloc && e.alloc < ft.g.pm.base + Concrete.privMax) &&
            !(e.off < 0) && !(e.off.toNat + n > ec.size) &&
            (loadSh ec e.alloc e.off.toNat line leaf).summary.bad.isNone
          if !okExp then
            fail s!"compare-exchange's expected value at line {line}" ms fs else
          let fs := { fs with fs := fs.fs.push x }
          let fs := if fs.rt then fs else { fs with rt := readsTainted ms e.alloc e.off n }
          if (match ev with | .int _ v => v == 0 | .flt _ v => v == 0 | _ => false) then go (answer (setDst ft taintedSh) (some z)) ms fs else
          match c.ops.store ft.g.pm rt z (.ptr 0 e) none with
          | .ok pm =>
            let ms := ms.modify e.alloc fun (ec, esp) =>
              (storeSh (writeSh ft.sh.path taintedSh) e.off.toNat ec leaf, esp)
            go (answer (setDst { ft with g := { ft.g with pm } } taintedSh) (some z)) ms fs
          | .error _ => fail s!"compare-exchange's expected value at line {line}" ms fs
        | _, _ => fail s!"compare-exchange's expected value at line {line}" ms fs
      | _, _ => fail s!"atomic out of bounds at line {line}" ms fs
    | _, _, _ => fail s!"atomic out of bounds at line {line}" ms fs
  | none, _ | _, none => fail s!"atomic out of bounds at line {line}" ms fs
  | some i, some (cell, _) =>
    if !c.inInit && writes && i.space == 2 then
      match ret, constWriteFnd ft.g.t.ctx line pa a q n with
      | some rt, .ok x =>
        let fs := { fs with fs := fs.fs.push x }
        if rt matches .void then go (answer ft none) ms fs
        else match c.zero rt with
          | .ok z => go (answer (setDst ft taintedSh) (some z)) ms fs
          | .error _ => fail "zero value" ms fs
      | _, _ => fail s!"atomic write to constant memory at line {line}" ms fs
    else
    -- PyTorch's two-word 64-bit atomic add emulation (`note_add32`): an add on the high word
    -- right after one on the low word of an 8-byte aligned device slot; SUSPECT when a
    -- second thread does it
    let l : Loc := ⟨i.space, q.alloc, q.off.toNat⟩
    let add32 := match op with
      | .air name => airOp == "add" && fk.isNone && w == 32 && (name.splitOn ".")[2]? == some "global"
      | _ => false
    let (ft, fs) := if !add32 then (ft, fs) else
      let last := ft.lastAdd
      let ft := { ft with lastAdd := some (l, line) }
      match last with
      | some (l0, line0) =>
        if !(l0.alloc == l.alloc && l0.off + 4 == l.off) || (l0.off + i.abase) % 8 != 0
            || i.space != 1 then (ft, fs) else
        let key := (l.alloc, l0.off)
        let me := (ft.g.t.ctx.tg, ft.g.t.ctx.lid)
        let seen := (fs.emu64.get? key).getD #[]
        if seen.contains me then (ft, fs) else
        let seen := seen.push me
        let fs := { fs with emu64 := fs.emu64.insert key seen }
        if seen.size != 2 then (ft, fs) else
        let f : Fnd := { kind := "atomic64-emulation", line, tg := me.1, lid := me.2,
                         rule := "", definite := false, other := some seen[0]!,
                         alloc := some l.alloc, offset := l0.off, bytes := 8, lowLine := line0 }
        (ft, { fs with fs := fs.fs.push f })
      | none => (ft, fs)
    -- the expected value of an `air.atomic` compare-exchange, read first (`load_slow`)
    let exp : Except String (Option (Nat × Nat × Sh)) := match eO, vals[0]? with
      | none, _ => .ok none
      | some _, some (Val.ptr _ e) => match ms.get? e.alloc with
        | some (ec, esp) =>
          if e.off < 0 || e.off.toNat + n > ec.size || esp == 1 || esp == 2 then
            .error s!"compare-exchange's expected value at line {line}"
          else
            let es := (loadSh ec e.alloc e.off.toNat line leaf).summary
            if es.bad.isSome then .error s!"compare-exchange of a poison-like value at line {line}"
            else .ok (some (e.alloc, e.off.toNat, es))
        | none => .error s!"compare-exchange's expected value at line {line}"
      | _, _ => .error s!"compare-exchange's expected value at line {line}"
    match exp with
    | .error why => fail why ms fs
    | .ok exp =>
    let rt (a : Nat) (o : Int) (fs : Acc) := if fs.rt then fs else { fs with rt := readsTainted ms a o n }
    let fs := match exp with
      | some (a, o, _) => rt a o fs
      | none => fs
    let fs := rt q.alloc q.off fs
    match convAll c.annotated ft line aout (gep := gepOf a) with
    | .error why => fail why ms fs
    | .ok gfs =>
    let fs := { fs with fs := fs.fs ++ gfs }
    -- a misaligned atomic (`check_access` with the access size as alignment)
    let misTy := cohTy.getD (.int w)
    let fs := if n > 1 && (q.off.toNat + i.abase) % n != 0 then
        { fs with fs := fs.fs.push (misFnd c.env.layout ft.g.t.ctx line pa a misTy q.alloc q.off n i.abase n) }
      else fs
    let osh := (loadSh cell q.alloc q.off.toNat line leaf).summary
    let ft := noteOrigin ft line (.one osh) false
    -- the new value: the operand's shadow, of a compare-exchange's success with the expected
    -- value's, of a read-modify-write with the old value's; raised on a tainted path
    let nv := match exp with
      | some (_, _, es) => comb sv es
      | none => if cO.isSome then comb sv sc else sv
    let storeOnly := airOp == "store"
    let ns := if storeOnly then nv else comb nv osh
    let ns := if taint then ns.raise else ns
    -- a poison-like value stored to device or constant memory (`store_value`)
    let rep := if (i.space == 1 || i.space == 2) && ns.bad.isSome then
        reportable (c.env.extent? q.alloc) i.space q.off n (.one ns) leaf else none
    let (out, ns, note) := match rep with
      | some (s, unknown) =>
        let f := (Finding.use? line pa s .store).map fun (f : Monitor.Finding) =>
          if unknown then f.weaken else f
        ((match f with | some f => #[f] | none => #[]), ({ lvl := .both } : Sh),
         if unknown then "; SUSPECT: the destination tensor's extent is unknown, so the value may land in allocator slack only" else "")
      | none => (#[], ns, "")
    match convAll c.annotated ft line out (some q.alloc) with
    | .error why => fail why ms fs
    | .ok fnds =>
    let sem : RaceDet.Sem := match ins.op with
      | .atomicrmw _ o .. => (llvmOrd o, 3, 3, true)
      | .cmpxchg o .. => (llvmOrd o, 3, 3, true)
      | .sync _ _ as _ =>
        if isCoh then (0, cohScope, 0, false)
        else match airOp with
          | "load" => airSem as 1 2 3
          | "cmpxchg" => airSem as 3 5 6
          | _ => airSem as 2 3 4
      | _ => (4, 1, 0, true)
    let p : PendAt := { alloc := q.alloc, off := q.off.toNat, n, space := i.space, osh, ns,
                        fnds := fnds.map fun (f : Fnd) => { f with note }, storeOnly,
                        dst := ft.g.t.pending, fk, back := exp.map fun (a, o, _) => (a, o),
                        taint, sem,
                        cmpTaint := (cO.isSome || exp.isSome) && !(exactSh (.one osh) &&
                          exactSh (.one ((exp.map (·.2.2)).getD sc))) }
    fnextRequest c nextF { ft with pendAt := some p, rtaint := false, plain := false } (.atomic op ty ptr vals line) ms fs

def fnextTexCall (go : FT → MemShs → Acc → Res) (ft : FT) (ins : PI) (name : String) (ty : Ty) (args : Array Val) (line : Nat)
    (ms : MemShs) (fs : Acc) : Res :=
  let opnds := match ins.op with | .ext _ _ as => as | _ => #[]
  let pa := ft.sh.path
  let zero (t : Ty) : Option Val := (c.zero t).toOption
  let ctx := ft.g.t.ctx
  match Texture.call c.tex fs.tex ms name (c.env.layout.resolve ty) args
      (opnds.map (shOf ft.sh.regs)) pa.high zero ctx.tidx ctx.tg ctx.lid line with
  | .error why => fail s!"{why} at line {line}" ms fs
  | .ok o =>
  match o.fnds.mapM (texFnd c.annotated ft line) with
  | .error why => fail why ms fs
  | .ok new =>
  let fs := { fs with fs := fs.fs ++ new, tex := o.dyn, rt := fs.rt || o.rt }
  match o.ans with
  | .now v s => go (answer (setDst ft s) v) o.ms fs
  | .texel l n k =>
    let y : Yield FT Mem := .load l n line (cont ft ft.g) fun ft bs => match k bs with
      | .ok (v, s) => cont' (setDst ft s) fun g => GroupEval.resumed g (some v)
      | .error why => cont' ft fun g => GroupEval.failed g (.unsupported s!"{why} at line {line}") line
    ⟨y, o.ms, fs, ft⟩
  | .write l bs =>
    let ft := { ft with quiet := true }
    ⟨.store l bs line (cont ft (GroupEval.resumed ft.g none)), o.ms, fs, ft⟩
  | .rmw l n upd =>
    let y : Yield FT Mem := .load (GroupEval.stateLoc l) n line (cont ft ft.g) fun ft bs =>
      match upd bs with
      | .ok (newBs, v?, s) =>
        let th := match v? with
          | some v => { ft.g with stage := .storesRet [(l, newBs)] line (some v) }
          | none => { ft.g with stage := .stores [(l, newBs)] line }
        cont' (setDst { ft with quiet := true } s) fun _ => th
      | .error why => cont' ft fun g => GroupEval.failed g (.unsupported s!"{why} at line {line}") line
    ⟨y, o.ms, fs, ft⟩

def fnextMatLoad (nextF : FT → MemShs → Acc → Res) (ft : FT) (ins : PI) (ty : Ty) (args : Array Val) (line : Nat) (ms : MemShs)
    (fs : Acc) : Res :=
  let opnds := match ins.op with | .ext _ _ as => as | _ => #[]
  let r : Except String Res := do
    let .vec n ety := ty | throw s!"simdgroup_matrix load type at line {line}"
    let (a, p0, p1) ← matAddrs ft (c.cd.size ety) opnds args 0
    let (ft, fs, s0, l0) ← elemLoad c ft a ety p0 line ms fs
    let (ft, fs, s1, l1) ← elemLoad c ft a ety p1 line ms fs
    let und : Shd := .one { bad := some { kind := .undef, line } }
    let ft := setDst ft (.many (#[s0, s1] ++ Array.replicate (n - 2) und))
    let z ← match c.zero ety with
      | .ok z => pure z
      | .error _ => throw "zero value"
    -- the elements to read, and those out of bounds before them (zero)
    let (rest, got) := match l0, l1 with
      | some a, some b => ([a, b], #[])
      | some a, none => ([a], #[])
      | none, some b => ([b], #[z])
      | none, none => ([], #[z, z])
    pure (nextF { ft with g := { ft.g with stage := .mload ety n line rest got } } ms fs)
  match r with
  | .ok res => res
  | .error why => fail why ms fs

def fnextMatStore (go : FT → MemShs → Acc → Res) (ft : FT) (ins : PI) (args : Array Val) (line : Nat) (ms : MemShs) (fs : Acc) : Res :=
  let opnds := match ins.op with | .ext _ _ as => as | _ => #[]
  let r : Except String (FT × MemShs × Acc × List (Loc × ByteArray)) := do
    let .vec es := args.getD 0 default | throw s!"simdgroup_matrix store value at line {line}"
    let some ety := es[0]? >>= Group.leafTy | throw s!"simdgroup_matrix store value at line {line}"
    let (a, p0, p1) ← matAddrs ft (c.cd.size ety) opnds args 1
    let sv := shOf ft.sh.regs (opnds.getD 0 (.const unset))
    let ft := { ft with rtaint := ft.sh.path.high || (addrUse true line ft.sh.path a #[]).2 }
    let aop := opnds.getD 1 (.const unset)
    let (ms, fs, w0) ← elemStore c ft a aop ety (es.getD 0 default) (sv.get 0) p0 line ms fs
    let (ms, fs, w1) ← elemStore c ft a aop ety (es.getD 1 default) (sv.get 1) p1 line ms fs
    pure (ft, ms, fs, w0.getD [] ++ w1.getD [])
  match r with
  | .ok (ft, ms, fs, ss) => match GroupEval.storesY (M := Mem) ft.g line ss with
    | .inl y => ⟨lift ft y, ms, fs, ft⟩
    | .inr th => go { ft with g := th } ms fs
  | .error why => fail why ms fs

def fnextCall (nextF go : FT → MemShs → Acc → Res) (ft : FT) (ins : PI) (e : ThreadEvent) (args : Array Val) (ms : MemShs) (fs : Acc) : Res :=
  match e with
  | .call name ty _ line =>
    -- a call of a function outside the kernel's AIR with a shared pointer (`faulted`)
    if isOutside name then
      ⟨.fault (.unsupported (stopMark ++ s!"{outsideCall name} (line {line})")) line ft, ms, fs, ft⟩
    else if name.startsWith "air.simdgroup_matrix_8x8_load" then fnextMatLoad c nextF ft ins ty args line ms fs
    else if name.startsWith "air.simdgroup_matrix_8x8_store" then fnextMatStore c go ft ins args line ms fs
    else if args.any (Texture.isHandle c.tex) then fnextTexCall c go ft ins name ty args line ms fs
    else if Render.isDiscardFragment name then
      if ty == .void then ⟨.done ft, ms, fs, ft⟩
      else fail s!"{name}: non-void render intrinsic" ms fs
    else if Render.isMeshIntrinsic name then
      if ty == .void then go (answer ft none) ms fs
      else fail s!"{name}: non-void render intrinsic" ms fs
    else if Raytracing.isHandleCall name then
      match Raytracing.checkNoCustomIft c.rtHandles name args with
      | .error why => fail why ms fs
      | .ok () =>
        if name.startsWith "air.reset_intersection_query." then
          go (answer ft none) ms fs
        else
          match c.zero ty with
          | .ok z => go (answer (setDst ft (.one { lvl := .apx })) (some z)) ms fs
          | .error f => fail (faultText f) ms fs
    else if name.startsWith "air.is_function_constant_defined" then
      match (args[0]? : Option Val) with
      | some (.ptr _ q) => match c.fcDefined.get? q.alloc with
        | some b => go (answer (setDst ft .exact) (some (.int 1 (if b then 1 else 0)))) ms fs
        | none => fail s!"{name}: unknown function constant at line {line}" ms fs
      | _ => fail s!"{name}: operand at line {line}" ms fs
    else if isFrexp name || isSincos name then
      let opnds := match ins.op with | .ext _ _ as => as | _ => #[]
      let s0 := shOf ft.sh.regs (opnds.getD 0 (.const unset))
      let rsh : Shd :=
        if isSincos name || frexpNonNormal (args.getD 0 default) || (Concrete.kindOf? ty == some .double)
        then .one s0.summary.approx else s0
      let a := (shOf ft.sh.regs (opnds.getD 1 (.const unset))).summary
      let n := if isFrexp name then frexpStoreBytes (args.getD 0 default) else sincosStoreBytes (args.getD 0 default)
      match args.getD 1 default with
      | .ptr _ q =>
        let isConst := !c.inInit && match sharedAcc c q n with | some i => i.space == 2 | none => false
        if c.shared.contains q.alloc && ((sharedAcc c q n).isNone || isConst) && q.off.natAbs < wildOff && (c.view q.alloc).isNone then
          let fndRes := if isConst then constWriteFnd ft.g.t.ctx line ft.sh.path a q n
            else accessFnd ft.g.t.ctx "oob-write" line ft.sh.path a q n
          match fndRes with
          | .error why => fail why ms fs
          | .ok x =>
            let retVal : Except String Val :=
              if isFrexp name then match Concrete.frexpVal c.env.layout name ty (args.getD 0 default) with
                | .ok (mv, _, _) => .ok mv | .error f => .error (faultText f)
              else match Concrete.sincosVal c.env.layout c.cd.ftz name ty (args.getD 0 default) with
                | .ok (sv, _, _) => .ok sv | .error f => .error (faultText f)
            match retVal with
            | .error why => fail why ms fs
            | .ok rv => go (answer (setDst ft rsh) (some rv)) ms { fs with fs := fs.fs.push x }
        else
          match memWrites c ft ins args ms true with
          | .ok ms => fnextRequest c nextF { setDst ft rsh with rtaint := false, plain := false } e ms (nanCopy fs ins args)
          | .error why => fail why ms fs
      | _ => fail s!"{name} destination at line {line}" ms fs
    else if !c.inInit && (name.startsWith "llvm.memcpy" || name.startsWith "llvm.memmove" || name.startsWith "llvm.memset") &&
        (match (args[0]? : Option Val), GroupEval.natArg args[2]? with
          | some (.ptr _ q), some n => n > 0 && (match sharedAcc c q n with | some i => i.space == 2 | none => false)
          | _, _ => false) then
      let opnds := match ins.op with | .ext _ _ as => as | _ => #[]
      let a := ((shOf ft.sh.regs (opnds.getD 0 (.const unset))).summary).join
        (shOf ft.sh.regs (opnds.getD 2 (.const unset))).summary
      match (args[0]? : Option Val), GroupEval.natArg args[2]? with
      | some (.ptr _ q), some n =>
        match constWriteFnd ft.g.t.ctx line ft.sh.path a q n with
        | .ok x => go (answer ft none) ms { fs with fs := fs.fs.push x }
        | .error why => fail why ms fs
      | _, _ => fail s!"{name} destination at line {line}" ms fs
    else if isOverlappingMemcpy c name args then
      let opnds := match ins.op with | .ext _ _ as => as | _ => #[]
      let sa (i : Nat) : Sh := (shOf ft.sh.regs (opnds.getD i (.const unset))).summary
      let x := memcpyOverlapFnd ft.g.t.ctx line ft.sh.path (sa 0) (sa 1) (sa 2)
      go (answer ft none) ms { fs with fs := fs.fs.push x }
    else match memWrites c ft ins args ms true with
      | .ok ms =>
        let opnds := match ins.op with | .ext _ _ as => as | _ => #[]
        let sa (i : Nat) : Sh := (shOf ft.sh.regs (opnds.getD i (.const unset))).summary
        let setTaint := name.startsWith "llvm.memset" &&
          (ft.sh.path.high || !(sa 0).isExact || !(sa 2).isExact)
        fnextRequest c nextF { ft with rtaint := setTaint, plain := false } e ms (nanCopy fs ins args)
      | .error why => fail why ms fs
  | _ => fnextRequest c nextF { ft with rtaint := false, plain := false } e ms fs

/-- One element of a thread-private `simdgroup_matrix` load from an `alloca`: checks bounds,
lifetime, misalignment, and address/data shadows just like `elemLoad`, returning the loaded
element and its shadow (zero and tainted on OOB/dead). -/
def elemPrivLoad (ft : FT) (a : Sh) (ety : Ty) (p : Val) (line : Nat) (ms : MemShs) (fs : Acc) :
    Except String (FT × Acc × Val × Shd) := do
  let pa := ft.sh.path
  let n := c.cd.size ety
  let pm := ft.g.pm
  let .ptr 0 q := p | throw s!"access of null, unknown or wild memory at line {line}"
  if nanLoad c.env.layout fs ety (c.home p) then throw s!"load of NaN bits at line {line}"
  let some al := ft.allocas.get? q.alloc
    | throw s!"access of null, unknown or wild memory at line {line}"
  if q.off.natAbs ≥ wildOff then throw s!"wild access at line {line}"
  let z ← match c.zero ety with
    | .ok z => pure z
    | .error _ => throw "zero value"
  match c.ops.load pm ety p none with
  | .ok v =>
    let (out, taint) := addrUse false line pa a #[]
    let new ← convAll c.annotated ft line out (gep := gepOf a) (acc := some (q, n))
    let size := ((pm.mem.get? (q.alloc - pm.base + firstId)).map (·.size)).getD 0
    let new := if n > 1 && q.off % n != 0 then
        let f := misFnd c.env.layout ft.g.t.ctx line pa a ety q.alloc q.off n 0 n
        new.push { f with allocaLine := some al, allocaSize := size }
      else new
    let s : Shd := match ltree c.env.layout 64 ety 0, ms.get? q.alloc with
      | some lt, some (cell, _) => loadSh cell q.alloc q.off.toNat line lt
      | _, _ => .one { lvl := .both }
    let fs := if fs.rt then fs else { fs with rt := readsTainted ms q.alloc q.off n }
    let ft := { noteOrigin ft line s with rtaint := pa.high || taint }
    pure (ft, { fs with fs := fs.fs ++ new }, v, if taint then s.raise else s)
  | .error (.oob id off msz size false) =>
    let pre := match a.bad with
      | some b => if b.kind == Shadow.Kind.gepOob then #[] else match Finding.use? line pa a .address with
        | some x => #[x]
        | none => #[]
      | none => #[]
    let pre ← convAll c.annotated ft line pre
    let x : Fnd := { kind := "oob-read", line, tg := ft.g.t.ctx.tg, lid := ft.g.t.ctx.lid,
                     rule := "out-of-bounds", alloc := some id, offset := off, bytes := msz,
                     allocaLine := some al, allocaSize := size,
                     definite := !pa.high && a.isExact && a.bad.isNone,
                     gepLine := (gepOf a).getD 0,
                     approx := a.bad.isNone && a.lvl == .apx }
    pure (ft, { fs with fs := fs.fs ++ pre.push x }, z, taintedSh)
  | .error (.dead id false) =>
    let t := ft.g.t
    let mine := t.allocs ++ t.stack.foldr (fun fr l => fr.allocs ++ l) []
    let ret := !mine.any (fun | .ptr _ q' => q'.alloc == id | _ => false)
    if !(a.isExact && a.bad.isNone) || (ret && fs.frees > reuseAfter) then
      throw s!"stopped at a fault (line {line}): {faultText (.dead id false)}"
    let size := ((pm.mem.get? (id - pm.base + firstId)).map (·.size)).getD 0
    let x : Fnd := { kind := "oob-read", line, tg := t.ctx.tg, lid := t.ctx.lid,
                     rule := "dead-object", alloc := some id, offset := q.off, bytes := n,
                     allocaLine := some al, allocaSize := size,
                     definite := !pa.high, afterReturn := ret }
    pure (ft, { fs with fs := fs.fs.push x }, z, taintedSh)
  | .error f => throw s!"stopped at a fault (line {line}): {faultText f}"

/-- One element of a thread-private `simdgroup_matrix` store to an `alloca`: checks bounds,
lifetime, misalignment, and updates thread-private memory and byte shadows (dropped on OOB/dead). -/
def elemPrivStore (ft : FT) (a : Sh) (aop : Opnd) (ety : Ty) (v : Val) (sv : Shd) (p : Val)
    (pm : Concrete.Priv) (line : Nat) (ms : MemShs) (fs : Acc) :
    Except String (Concrete.Priv × MemShs × Acc) := do
  let pa := ft.sh.path
  let (ms, mw) := match (c.mp.fns[ft.g.t.fn]?).getD none with
    | some mf => addrTaint c.env mf ft.g.t.regs ft.sh.regs pa aop a ms
    | none => (taintEverything ms, 2)
  let fs := (nanStore fs v (c.home p)).stamp mw
  let fs := if exactSh (.one a) then fs else { fs with mw := fs.mw + 1 }
  let n := c.cd.size ety
  let .ptr 0 q := p | throw s!"access of null, unknown or wild memory at line {line}"
  let some al := ft.allocas.get? q.alloc
    | throw s!"access of null, unknown or wild memory at line {line}"
  if q.off.natAbs ≥ wildOff then throw s!"wild access at line {line}"
  match c.ops.store pm ety v p none with
  | .ok pm' =>
    let (out, taint) := addrUse true line pa a #[]
    let new ← convAll c.annotated ft line out (gep := gepOf a) (acc := some (q, n))
    let size := ((pm'.mem.get? (q.alloc - pm'.base + firstId)).map (·.size)).getD 0
    let new := if n > 1 && q.off % n != 0 then
        let f := misFnd c.env.layout ft.g.t.ctx line pa a ety q.alloc q.off n 0 n
        new.push { f with allocaLine := some al, allocaSize := size }
      else new
    let sv := if taint || pa.high then sv.raise else sv
    let some lt := ltree c.env.layout 64 ety 0 | throw s!"simdgroup_matrix element type at line {line}"
    let ms := match ms.get? q.alloc with
      | some _ => ms.modify q.alloc fun (cell, sp) => (storeSh sv q.off.toNat cell lt, sp)
      | none => taintEverything ms
    pure (pm', ms, { fs with fs := fs.fs ++ new })
  | .error (.oob id off msz size true) =>
    let pre := match a.bad with
      | some b => if b.kind == Shadow.Kind.gepOob then #[] else match Finding.use? line pa a .address with
        | some x => #[x]
        | none => #[]
      | none => #[]
    let pre ← convAll c.annotated ft line pre
    let x : Fnd := { kind := "oob-write", line, tg := ft.g.t.ctx.tg, lid := ft.g.t.ctx.lid,
                     rule := "out-of-bounds", alloc := some id, offset := off, bytes := msz,
                     allocaLine := some al, allocaSize := size,
                     definite := !pa.high && a.isExact && a.bad.isNone,
                     gepLine := (gepOf a).getD 0,
                     approx := a.bad.isNone && a.lvl == .apx }
    pure (pm, ms, { fs with fs := fs.fs ++ pre.push x })
  | .error (.dead id true) =>
    let t := ft.g.t
    let mine := t.allocs ++ t.stack.foldr (fun fr l => fr.allocs ++ l) []
    let ret := !mine.any (fun | .ptr _ q' => q'.alloc == id | _ => false)
    if !(a.isExact && a.bad.isNone) || (ret && fs.frees > reuseAfter) then
      throw s!"stopped at a fault (line {line}): {faultText (.dead id true)}"
    let size := ((pm.mem.get? (id - pm.base + firstId)).map (·.size)).getD 0
    let x : Fnd := { kind := "oob-write", line, tg := t.ctx.tg, lid := t.ctx.lid,
                     rule := "dead-object", alloc := some id, offset := q.off, bytes := n,
                     allocaLine := some al, allocaSize := size,
                     definite := !pa.high, afterReturn := ret }
    pure (pm, ms, { fs with fs := fs.fs.push x })
  | .error f => throw s!"stopped at a fault (line {line}): {faultText f}"

def fnextPrivMat (go : FT → MemShs → Acc → Res) (ft : FT) (ins : PI) (name : String)
    (ty : Ty) (opnds : Array Opnd) (ms : MemShs) (fs : Acc) : Res :=
  let line := ins.line
  let t := ft.g.t
  let args := opnds.map (fetch t.regs)
  let r : Except String (FT × MemShs × Acc) :=
    if hasSub name "_load" then do
      let .vec n ety := c.env.layout.resolve ty | throw s!"simdgroup_matrix load type at line {line}"
      let ety := c.env.layout.resolve ety
      let (a, p0, p1) ← matAddrs ft (c.cd.size ety) opnds args 0
      let (ft, fs, v0, s0) ← elemPrivLoad c ft a ety p0 line ms fs
      let (ft, fs, v1, s1) ← elemPrivLoad c ft a ety p1 line ms fs
      let und : Shd := .one { bad := some { kind := .undef, line } }
      let v : Val := .vec (#[v0, v1] ++ Array.replicate (n - 2) (.undef ety))
      let s : Shd := .many (#[s0, s1] ++ Array.replicate (n - 2) und)
      let ft := skip ft ins (some v) s
      pure ({ ft with g := { ft.g with t := { ft.g.t with steps := ft.g.t.steps + 1 } } }, ms, fs)
    else do
      let .vec es := args.getD 0 default | throw s!"simdgroup_matrix store value at line {line}"
      let some ety := es[0]? >>= Group.leafTy | throw s!"simdgroup_matrix store value at line {line}"
      let (a, p0, p1) ← matAddrs ft (c.cd.size ety) opnds args 1
      let sv := shOf ft.sh.regs (opnds.getD 0 (.const unset))
      let aop := opnds.getD 1 (.const unset)
      let (pm, ms, fs) ← elemPrivStore c ft a aop ety (es.getD 0 default) (sv.get 0) p0 ft.g.pm line ms fs
      let (pm, ms, fs) ← elemPrivStore c ft a aop ety (es.getD 1 default) (sv.get 1) p1 pm line ms fs
      let ft := skip ft ins none .exact
      pure ({ ft with g := { ft.g with pm, t := { ft.g.t with steps := ft.g.t.steps + 1 } } }, ms, fs)
  match r with
  | .ok (ft, ms, fs) => go ft ms fs
  | .error why => fail why ms fs

def fnextGoUlp (ft : FT) (ins : PI) (high : Bool) (o : Eval.Out Concrete.Priv Unit) (sh' : TSh) :
    Eval.Out Concrete.Priv Unit × TSh × Std.HashMap Nat SpecUlp.Interval :=
  if c.dx.isSome then (o, sh', {}) else
  let fm := ins.note &&& Eval.noteFastMath != 0
  let needUlp := !ft.ivs.isEmpty || (match ins.op with
    | .ext name (.float k) _ => (SpecUlp.specUlp name k fm).isSome
    | _ => false)
  if !needUlp then (o, sh', ft.ivs)
  else match o with
  | .next t' pm a =>
    let ivs0 := ft.ivs
    let ivs1 :=
      if ins.op matches .call .. || ins.op matches .ret .. ||
          (match ins.op with | .ext name _ _ => name == "airlean.indirect_call" | _ => false) then
        ({} : Std.HashMap Nat SpecUlp.Interval)
      else
        let m1 := if ins.dst != 0 then ivs0.erase ins.dst else ivs0
        match ins.op with
        | .br e => e.moves.foldl (fun m (d, _) => m.erase d) m1
        | .condbr _ et ef =>
          ef.moves.foldl (fun m (d, _) => m.erase d) (et.moves.foldl (fun m (d, _) => m.erase d) m1)
        | .switch _ ed cs =>
          let m2 := ed.moves.foldl (fun m (d, _) => m.erase d) m1
          cs.foldl (fun m (_, e) => e.moves.foldl (fun m' (d, _) => m'.erase d) m) m2
        | _ => m1
    let hasIv : Opnd → Bool
      | .reg r => ivs0.contains r
      | .const _ => false
    let ivOf (op : Opnd) : Option SpecUlp.Interval :=
      match op with
      | .reg r =>
        match ivs0.get? r with
        | some iv => some iv
        | none =>
          if exactSh (shOf sh'.regs op) then
            match fetch t'.regs op with
            | .flt k b => SpecUlp.point k b
            | _ => none
          else none
      | .const (.flt k b) => SpecUlp.point k b
      | _ => none
    let ftz := c.cd.ftz
    match ins.op with
    | .ext name rty args =>
      if ins.dst != 0 && !high then
        match SpecUlp.airConvertInt? name, rty, args.toList with
        | some (signed, w), .int w', [x] =>
          if w == w' && hasIv x then
            match (ivOf x).bind (SpecUlp.fptoiIv signed w) with
            | some bits =>
              let v := Val.int w bits
              (.next { t' with regs := t'.regs.setIfInBounds ins.dst v } pm a,
               { sh' with regs := sh'.regs.setIfInBounds ins.dst .exact }, ivs1)
            | none => (o, sh', ivs1)
          else (o, sh', ivs1)
        | _, _, [xa, xb, xc] =>
          if SpecUlp.isFmaName name && (hasIv xa || hasIv xb || hasIv xc) then
            match ivOf xa, ivOf xb, ivOf xc with
            | some ia, some ib, some ic =>
              match SpecUlp.fmaIv ftz ia ib ic with
              | some iv => (o, sh', ivs1.insert ins.dst iv)
              | none => (o, sh', ivs1)
            | _, _, _ => (o, sh', ivs1)
          else if args.all (fun x => exactSh (shOf sh'.regs x)) then
            match SpecUlp.evalCall name ftz rty (args.map (fetch t'.regs)) fm with
            | some iv => (o, sh', ivs1.insert ins.dst iv)
            | none => (o, sh', ivs1)
          else (o, sh', ivs1)
        | _, _, _ =>
          if args.all (fun x => exactSh (shOf sh'.regs x)) then
            match SpecUlp.evalCall name ftz rty (args.map (fetch t'.regs)) fm with
            | some iv => (o, sh', ivs1.insert ins.dst iv)
            | none => (o, sh', ivs1)
          else (o, sh', ivs1)
      else (o, sh', ivs1)
    | .fneg _ _ x =>
      if ins.dst != 0 && !high && hasIv x then
        match (ivOf x).bind SpecUlp.fnegIv with
        | some iv => (o, sh', ivs1.insert ins.dst iv)
        | none => (o, sh', ivs1)
      else (o, sh', ivs1)
    | .fbin op fl _ x y =>
      if ins.dst != 0 && !high && (hasIv x || hasIv y) then
        match ivOf x, ivOf y with
        | some ix, some iy =>
          match SpecUlp.fbinIv op ftz ix iy fl with
          | some iv => (o, sh', ivs1.insert ins.dst iv)
          | none => (o, sh', ivs1)
        | _, _ => (o, sh', ivs1)
      else (o, sh', ivs1)
    | .fcmp pred _ _ x y =>
      if ins.dst != 0 && !high && (hasIv x || hasIv y) then
        match ivOf x, ivOf y with
        | some ix, some iy =>
          match SpecUlp.fcmpIv pred ix iy with
          | some bres =>
            let v := Val.int 1 (if bres then 1 else 0)
            (.next { t' with regs := t'.regs.setIfInBounds ins.dst v } pm a,
             { sh' with regs := sh'.regs.setIfInBounds ins.dst .exact }, ivs1)
          | none => (o, sh', ivs1)
        | _, _ => (o, sh', ivs1)
      else (o, sh', ivs1)
    | .cast op _ (.float _) (.int w) x _ =>
      if ins.dst != 0 && !high && (op == .fptosi || op == .fptoui) && hasIv x then
        match (ivOf x).bind (SpecUlp.fptoiIv (op == .fptosi) w) with
        | some bits =>
          let v := Val.int w bits
          (.next { t' with regs := t'.regs.setIfInBounds ins.dst v } pm a,
           { sh' with regs := sh'.regs.setIfInBounds ins.dst .exact }, ivs1)
        | none => (o, sh', ivs1)
      else (o, sh', ivs1)
    | _ => (o, sh', ivs1)
  | .stop .. => (o, sh', if ins.dst != 0 then ft.ivs.erase ins.dst else ft.ivs)

def fnextGoTail (nextF go : FT → MemShs → Acc → Res) (ft : FT) (ins : PI)
    (o : Eval.Out Concrete.Priv Unit) (sh' : TSh) (acc divs : Array Monitor.Finding)
    (ms : MemShs) (fs : Acc) (tracked : Bool) (proof : Option Proof) : Res :=
  let ft := if tracked then { ft with proof } else ft
  let early : Option Res := if !tracked then none else
  match proof, o with
    | some p, .next t' pm _ | some p, .stop _ t' pm _ =>
      if p.result.isSome then
        let ft := { ft with g := { ft.g with t := { t' with steps := p.steps0 }, pm }, sh := sh' }
        some ⟨.fault .budget p.line ft, ms, fs, ft⟩
      else if o matches .next .. &&
          (ins.op matches .br .. || ins.op matches .condbr .. || ins.op matches .switch ..) then
        some (go { ft with g := { ft.g with t := t', pm }, sh := sh' } ms fs)
      else none
    | _, _ => none
  match early with
  | some res => res
  | none =>
  if spunOut ft.g.stepCap ins.op o then
    let ft := match o with
      | .next t' pm _ | .stop _ t' pm _ => { ft with g := { ft.g with t := t', pm }, sh := sh' }
    ⟨.fault .budget ins.line ft, ms, fs, ft⟩ else
  match o with
  | .next t' pm _ =>
    -- a misaligned access of thread memory (`check_access`): reported when it is in bounds
    let fs := match ins.op with
      | .load ty a (some al) | .store ty _ a (some al) => match fetch t'.regs a with
        | .ptr 0 q =>
          if al > 1 && q.off % al != 0 then
            let size := ((pm.mem.get? (q.alloc - pm.base + firstId)).map (·.size)).getD 0
            let f := misFnd c.env.layout t'.ctx ins.line sh'.path (shOf sh'.regs a).summary ty
              q.alloc q.off (c.cd.size ty) 0 al
            let f := { f with allocaLine := ft.allocas.get? q.alloc, allocaSize := size }
            { fs with fs := fs.fs.push f }
          else fs
        | _ => fs
      | _ => fs
    match ins.op with
    | .store _ v a _ =>
      go { ft with g := { ft.g with t := t', pm }, sh := sh' } ms (nanStore fs (fetch t'.regs v) (fetch t'.regs a))
    | .ext name _ as =>
      if name == "airlean.indirect_call" then
        go { ft with g := { ft.g with t := t', pm }, sh := sh' } ms fs
      else
      -- `llvm.assume(false)`: a SUSPECT undef-use without a rule in the interpreter, none
      -- when the condition is poison-like (`intrinsics`, assume)
      let assumeFalse := name.startsWith "llvm.assume" &&
        (as[0]?.map (fetch t'.regs) matches some (.int _ 0)) &&
        (as[0]?.map fun x => (shOf sh'.regs x).summary.bad.isNone).getD false
      let fs := if !assumeFalse then fs else
        { fs with fs := fs.fs.push { kind := "undef-use", line := ins.line, tg := t'.ctx.tg,
                                     lid := t'.ctx.lid, rule := "", definite := false } }
      let ft := { ft with g := { ft.g with t := t', pm }, sh := sh' }
      let args := as.map (fetch t'.regs)
      let fs := if !isOverlappingMemcpy c name args then fs else
        let sa (i : Nat) : Sh := (shOf sh'.regs (as.getD i (.const unset))).summary
        { fs with fs := fs.fs.push (memcpyOverlapFnd t'.ctx ins.line sh'.path (sa 0) (sa 1) (sa 2)) }
      match memWrites c ft ins args ms false with
      | .ok ms => go ft ms (nanCopy fs ins args)
      | .error why => fail why ms fs
    | .load ty a _ =>
      let fs := if fs.rt then fs else match fetch t'.regs a with
        | .ptr _ q => { fs with rt := readsTainted ms q.alloc q.off (c.cd.size ty) }
        | _ => { fs with rt := true }
      let ft := { ft with g := { ft.g with t := t', pm }, sh := sh' }
      go (noteOrigin ft ins.line (sh'.regs.getD ins.dst .exact)) ms fs
    | .ibin .. | .cast .. =>
      let ft := { ft with g := { ft.g with t := t', pm }, sh := sh' }
      go (if ft.partRead && !c.ptrLines.contains ins.line then narrow (insFn c t').code ft ins else ft) ms fs
    | .alloca .. =>
      let ft := match t'.regs[ins.dst]? with
        | some (.ptr _ q) => { ft with allocas := ft.allocas.insert q.alloc ins.line }
        | _ => ft
      go { ft with g := { ft.g with t := t', pm }, sh := sh' } ms fs
    | _ => go { ft with g := { ft.g with t := t', pm }, sh := sh' } ms fs
  | .stop e t' pm _ =>
    let ft := { ft with g := { ft.g with t := t', pm }, sh := sh' }
    match e with
    | .fault f line => fnextFaulted c go ft ins f line acc divs ms fs
    | .done _ => ⟨.done ft, ms, fs, ft⟩
    | .load ty ptr al line => fnextLoad c nextF go ft ins ty ptr al line ms fs
    | .store ty v ptr al line => fnextStore c nextF go ft ins ty v ptr al line ms fs ((c.mp.fns[t'.fn]?).getD none)
    | .barrier simd args prio l =>
      -- the interpreter takes flags that are not a constant as 3 (`intrinsics._barrier`)
      let e := match ins.op with
        | .sync _ _ as _ =>
          if as[0]? matches some (Opnd.reg _) then .barrier simd (args.set! 0 (.int 32 3)) prio l else e
        | _ => e
      fnextRequest c nextF { ft with barTaint := sh'.path.high } e ms fs
    | .simd .. =>
      let args := match ins.op with
        | .sync _ _ as _ => as
        | _ => #[]
      let shs := args.map (shOf ft.sh.regs)
      fnextRequest c nextF { ft with collIn := if shs.all exactSh then #[] else shs } e ms fs
    | .atomic op ty ptr vals line => fnextAtomic c nextF go ft ins op ty ptr vals line ms fs
    | .call _ _ args _ => fnextCall c nextF go ft ins e args ms fs
    | .fence .. => fnextRequest c nextF { ft with fence := some (fenceSem ins.op) } e ms fs

def fnextGoPost (nextF go : FT → MemShs → Acc → Res) (ft : FT) (ins : PI) (high : Bool)
    (o : Eval.Out Concrete.Priv Unit) (sh' : TSh) (ivs' : Std.HashMap Nat SpecUlp.Interval)
    (ms : MemShs) (fs : Acc) (out : Array Monitor.Finding) : Res :=
  let ft := match o with
    | .next t' pm _ | .stop _ t' pm _ => { ft with g := { ft.g with t := t', pm }, sh := sh', ivs := ivs' }
  let gep := match ins.op with
    | .load _ a _ | .store _ _ a _ => gepOf (shOf sh'.regs a).summary
    | _ => none
  -- an access out of bounds of thread memory, a division by zero: decided at the fault
  let (acc, divs, out) := if out.isEmpty then (#[], #[], out) else
    let (acc, out) := out.partition (·.basis matches .access ..)
    let (divs, out) := out.partition fun f => f.basis matches .div .. || f.basis matches .divOverflow ..
    (acc, divs, out)
  match if out.isEmpty then .ok #[] else convAll c.annotated ft ins.line out (gep := gep) with
  | .error why => fail why ms fs
  | .ok new =>
  let fs := { fs with fs := fs.fs ++ new }
  -- past the step budget, checked where the interpreter checks it, after a jump to another
  -- block (`_step_room`): the proof of non-termination starts (`proofStart`), unless a
  -- spinner given up on ran out of its spin budget first (`spunOut`, `_SpinStuck`)
  let start : Bool := ft.proof.isNone && match o with
    | .next t' _ _ =>
      let cap := match ft.g.stepCap with
        | some n => min n c.cap
        | none => c.cap
      spunOut (some cap) ins.op o && !(ft.g.stepCap.isSome && t'.steps < c.cap)
    | _ => false
  let tracked := ft.proof.isSome || start
  match (if !tracked then .ok none else match ft.proof, o with
    | some p, _ => .ok (some (proofPost c ins o sh'.regs { p with gated := false }))
    | none, .next t' _ _ =>
      (proofStart c t' high (fs.oobw || fs.fs.any (·.kind == "oob-write"))).map some
    | none, _ => .ok none : Except String (Option Proof)) with
  | .error why => fail why ms fs
  | .ok proof =>
  fnextGoTail c nextF go ft ins o sh' acc divs ms fs tracked proof

def fnextGoStep (nextF go : FT → MemShs → Acc → Res) (ft : FT) (ins : PI)
    (nanPriv : Option Bool) (mw : Nat) (ms : MemShs) (fs : Acc) : Res :=
  let t := ft.g.t
  -- the step updates the registers, shadows and memory in place when nothing else holds
  -- them: after it, an operand's value and shadow are read from the new ones (SSA)
  -- (only a tainted copy of thread memory keeps the state before the step: `taintCopy`)
  let pre := if taintedCopy ft ins then some (ft, ms) else none
  let (tsh, pm) := (ft.sh, ft.g.pm)
  let (mw0, high) := (tsh.mw, tsh.path.high)
  let ft := { ft with g := { ft.g with t := default, pm := default }, sh := default }
  let fs := if ins.op matches .ret .. then { fs with frees := fs.frees + t.allocs.length } else fs
  let ⟨o, sh', ms, out⟩ := mstep c.env c.ops c.prog c.mp t pm tsh ms #[]
  -- the traced thread's step waits for its next one (`WitTrace.pend`)
  let fs := match fs.tr with
    | some w =>
      if w.hit || !w.cur then fs else
      let reg := match o with
        | .next .. =>
          if ins.op matches .ret .. ||
              (match ins.op with | .ext name _ _ => name == "airlean.indirect_call" | _ => false)
          then 0 else ins.dst
        | .stop e .. => match e with
          | .load .. | .atomic .. => ins.dst
          | _ => 0
      { fs with tr := some { w with pend := some (ins.line, reg, w.n0) } }
    | none => fs
  -- a tainted copy of thread memory: the interpreter's shadows, not `callWrites`'
  match (match o, pre with
      | .next .., some (ft0, ms0) => (taintCopy c ft0 ins ms0).map some
      | _, _ => .ok none) with
  | .error why => fail why ms fs
  | .ok cp =>
  let (sh', ms) := match cp with
    | some (ms, l) => ({ sh' with mw := max mw0 l }, ms)
    | none => (sh', ms)
  let fs := if sh'.mw > fs.lvl || fs.stamped != fs.fs.size then fs.stamp sh'.mw else fs
  -- the interpreter counts only whole allocations (`_taint_whole`), which raise the may-write
  -- fallback: while it is none, every write tainted exact bytes only (`Run.mw`). A store
  -- of shared memory is counted where its address taints (`store`).
  let fs := if mw == 0 || fs.lvl == 0 || o matches .stop (.store ..) _ _ _ then fs
    else { fs with mw := fs.mw + mw }
  -- poison an instruction made: the interpreter's bits instead, its messages on the shadow
  -- (`pyBits`, `tagOvf`)
  let (o, sh', fs) := match o, ins.op with
    | .next t' pm a, .ibin .. | .next t' pm a, .cast .fptosi .. | .next t' pm a, .cast .fptoui ..
    | .next t' pm a, .ext .. =>
      let v := t'.regs.getD ins.dst default
      if !hasPoison v then (o, sh', fs) else
      match pyBits c.ops t'.regs ins.op v with
      | some (x, msgs) =>
        let (s, ovf) := tagOvf ins.line msgs fs.ovf (sh'.regs.getD ins.dst .exact)
        (.next { t' with regs := t'.regs.setIfInBounds ins.dst x } pm a,
         { sh' with regs := sh'.regs.setIfInBounds ins.dst s }, { fs with ovf })
      | none => (o, sh', fs)
    | .next .., .load .. =>
      if nanPriv != some true then (o, sh', fs) else
      (o, { sh' with regs := sh'.regs.modify ins.dst Shd.approx }, fs)
    | .next t' pm a, .gep _ _ b _ _ =>
      -- a GEP far out of its base's window: the interpreter's `WILD`, tainted (`gepFar`)
      match fetch t'.regs b, t'.regs.getD ins.dst default with
      | .ptr _ pb, .ptr as q =>
        if !gepFar pb q then (o, sh', fs) else
        (.next { t' with regs := t'.regs.setIfInBounds ins.dst (.ptr as ⟨0, wild⟩) } pm a,
         { sh' with regs := sh'.regs.setIfInBounds ins.dst (taintSh (sh'.regs.getD ins.dst .exact)) },
         fs)
      | _, _ => (o, sh', fs)
    | _, _ => (o, sh', fs)
  -- stage D's approximations and Monte-Carlo perturbation (`DiffExec.untie`, `post`)
  let (o, sh') := match c.dx, o with
    | some dx, .next t' pm a =>
      if ins.dst == 0 || !DiffExec.applies ins.op then (o, sh') else
      let s := DiffExec.untie dx ins t'.regs (shOf sh'.regs) (sh'.regs.getD ins.dst .exact)
      let (s, v?) := DiffExec.post dx ins t'.regs s t'.ctx t'.steps
      let sh' := { sh' with regs := sh'.regs.setIfInBounds ins.dst s }
      match v? with
      | some v => (.next { t' with regs := t'.regs.setIfInBounds ins.dst v } pm a, sh')
      | none => (o, sh')
    | _, _ => (o, sh')
  -- a `ptrtoint` constant operand: the result joins its taint (`ptrLines`)
  let isIndCall : Bool := match ins.op with | .ext name _ _ => name == "airlean.indirect_call" | _ => false
  let sh' := if c.ptrLines.isEmpty || ins.dst == 0 || isIndCall || !c.ptrLines.contains ins.line then sh' else
    { sh' with regs := sh'.regs.modify ins.dst fun s => s.map ptrSh }
  -- Spec-ULP interval tracking (`Sem.SpecUlp`): enclose approximate math calls and collapse
  -- comparisons / integer conversions to exact only when every float in [lo, hi] agrees.
  let (o, sh', ivs') := fnextGoUlp c ft ins high o sh'
  fnextGoPost c nextF go ft ins high o sh' ivs' ms fs out

def fnextGoBody (nextF go : FT → MemShs → Acc → Res) (ft : FT) (ms : MemShs) (fs : Acc) : Res :=
  let t := ft.g.t
  let ins := insAt c t
  -- the proof of non-termination: the answered result's shadow, then the next instruction
  -- (`proofPre`); its end stops the thread with the budget fault (`runTg`)
  -- (one test while no proof runs: the check goes round once more, `gated`)
  if (match ft.proof with
      | some p => !p.gated
      | none => false) then
    let p := ft.proof.getD default
    let p : Except String Proof :=
      if p.chk != 0 && !exactSh (ft.sh.regs.getD p.chk .exact) then .ok { p with result := some none }
      else (proofPre c t ft.sh.regs ins { p with chk := 0 }).map fun
        | some p => p
        | none => { p with result := some none }
    match p with
    | .error why => fail why ms fs
    | .ok p =>
      if p.result.isSome then
        let ft := { ft with proof := some p, g := { ft.g with t := { t with steps := p.steps0 } } }
        ⟨.fault .budget p.line ft, ms, fs, ft⟩
      else go { ft with proof := some { p with gated := true } } ms fs
  else
  if (match ins.op with | .ext name _ _ => Tensor.isTensor name | _ => false) then
    if ft.proof.isSome then fail s!"a tensor operation in the proof at line {ins.line}" ms fs
    else tensorGo c ft ins ms fs else
  -- a `simdgroup_matrix` load or store of thread memory (`alloca`): check its elements
  -- directly against thread-private memory (`fnextPrivMat`); shared memory goes through
  -- `fnextMatLoad` / `fnextMatStore`.
  let privMat? : Option (String × Ty × Array Opnd) := match ins.op with
    | .ext name ty as =>
      if name.startsWith "air.simdgroup_matrix" &&
          (hasSub name "_load" || hasSub name "_store") &&
          !as.any (c.prog.shared ∘ fetch t.regs) then some (name, ty, as)
      else none
    | _ => none
  if let some (name, ty, as) := privMat? then
    fnextPrivMat c go ft ins name ty as ms fs else
  -- non-float bits of a NaN the kernel stored in thread memory: APPROX after the step
  -- (`Machine.load_slow`; one of shared memory is checked by the scheduler against the bytes
  -- it reads, `nanLd`)
  let nanPriv : Option Bool := match ins.op with
    | .load ty a _ => match c.home (fetch t.regs a) with
      | h@(.ptr _ q) =>
        if !nanLoad c.env.layout fs ty h || c.shared.contains q.alloc then some false else
        nanBits c.env.layout ty q.off.toNat fun o =>
          match c.ops.load ft.g.pm (.int 8) (.ptr 0 ⟨q.alloc, o⟩) none with
          | .ok (.int _ b) => some b.toUInt8
          | _ => none
      | _ => some false
    | _ => some false
  if nanPriv.isNone then fail s!"load of NaN bits at line {ins.line}" ms fs else
  -- a write through a non-exact address, or a branch on a non-exact condition: the
  -- interpreter taints what it may write, each time counting up to every writable byte
  -- (`MW_BUDGET`); a branch twice (`taint_region`, `region_end`)
  let mw := match ins.op with
    | .store _ _ a _ => if exactSh (shOf ft.sh.regs a) then 0 else 1
    | .condbr a .. | .switch a .. => if exactSh (shOf ft.sh.regs a) then 0 else 2
    | .ext name _ as =>
      if name == "airlean.indirect_call" && !exactSh (shOf ft.sh.regs (as.getD 0 (.const unset))) then 2
      else if (name.startsWith "llvm.memcpy" || name.startsWith "llvm.memmove") &&
          !(exactSh (shOf ft.sh.regs (as.getD 0 (.const unset))) &&
            exactSh (shOf ft.sh.regs (as.getD 2 (.const unset)))) then 1 else 0
    | _ => 0
  -- a tainted branch whose region holds a barrier, fence or atomic (`branch_shadow`'s
  -- `ctl_sync`)
  let fs := if mw == 2 && !fs.syncTaint && ctlSyncAt c t then { fs with syncTaint := true } else fs
  -- stage D's probes (`DiffExec.probe`)
  let fs := if c.dx.isNone then fs else
    let dev := match c.mp.fns[t.fn]? with
      | some (some mf) => mf.devStores.getD (mf.blockOf.getD t.pc 0) true
      | _ => true
    { fs with dx := DiffExec.probe fs.dx ins (shOf ft.sh.regs) dev (t.depth == 0) }
  -- a tainted region with a texture write (`Texture.atBranch`)
  match texBranch c ft ins mw ms fs with
  | .error why => fail why ms fs
  | .ok (ms, fs) => fnextGoStep c nextF go ft ins nanPriv mw ms fs

def fnextGo (nextF go : FT → MemShs → Acc → Res) (ft : FT) (ms : MemShs) (fs : Acc) : Res :=
  let t := ft.g.t
  -- the trace of one thread (`WitTrace`): its last step done, unless it made the finding
  let fs := match fs.tr with
    | none => fs
    | some w =>
      let cur := w.isWit t.ctx.tg t.ctx.lid
      let w := match w.pend with
        | some (_, reg, n0) =>
          if !cur then w
          else if (fs.fs.extract n0 fs.fs.size).any (fun f =>
              w.stops f.kind f.line f.tg f.lid && !lateUninit w f) then w.found true
          else w.commit (if reg == 0 then none else t.regs[reg]?)
        | none => w
      { fs with tr := some { w with cur, n0 := fs.fs.size } }
  fnextGoBody c nextF go ft ms fs

def fnextEntry (go : FT → MemShs → Acc → Res) (ft : FT) (ms : MemShs) (fs : Acc) : Res :=
  let (ft, ms, fs) := match ft.pendAt with
    | some p => match p.got with
      | some w => atomicDone ft p w ms fs
      | none => (ft, ms, fs)
    | none => (ft, ms, fs)
  -- a spinner's next request is its spin-wait (`GroupEval.next`): the scheduler wakes it or
  -- parks the threadgroup (`runTg`)
  if ft.g.spinning then ⟨lift ft (GroupEval.next (M := Mem) c.ops c.prog c.cd c.cap ft.g), ms, fs, ft⟩ else
  match ft.g.stage with
  | .run => go ft ms fs
  | .mload ety n line [] got =>
    -- a `simdgroup_matrix` load read its elements (`matLoad`); an element out of bounds is zero
    match c.zero ety with
    | .ok z =>
      let got := got ++ Array.replicate (2 - got.size) z
      let v : Val := .vec (got ++ Array.replicate (n - got.size) (.undef ety))
      go { ft with g := GroupEval.resumed ft.g (some v) } ms fs
    | .error _ => fail "zero value" ms fs
  | _ => ⟨lift ft (GroupEval.next (M := Mem) c.ops c.prog c.cd c.cap ft.g), ms, fs, ft⟩

/-- Run thread `ft` for at most `fuel` internal steps until its next scheduler request,
with the monitor on every step (`entry = true` at the outer `fnext` entrypoint, `false`
inside the inner `go` loop). Total by structural recursion on `fuel`. -/
def fnextFuel : Nat → Bool → FT → MemShs → Acc → Res
  | 0, _, _, ms, fs => fail "fnext fuel exhausted" ms fs
  | fuel + 1, true, ft, ms, fs => fnextEntry c (fnextFuel fuel false) ft ms fs
  | fuel + 1, false, ft, ms, fs => fnextGo c (fnextFuel fuel true) (fnextFuel fuel false) ft ms fs

/-- Run thread `ft` until its next scheduler request, with the monitor on every step.
Fuel covers both the thread's step budget `c.cap` and the non-termination cycle proof
(`maxEntries` block entries after `c.cap`). -/
def fnext (ft : FT) (ms : MemShs) (fs : Acc) : Res :=
  fnextFuel c (2 * c.cap + 64 * maxEntries + 100000) true ft ms fs
end

/-! ## The run loop -/

/-- What the inter-dispatch checker (`airlean/hazard/access.py`, docs/lean.md "Inter-dispatch
ordering and the Metal API") takes from a run: for each tracked allocation (by id, with its size) and kind of access
(0 read, 1 write, 2 atomic), one byte per byte of the allocation, bit 0 set by an access through
an exact address on an exact path, bit 1 by any other (the interpreter's `AccessMachine.rec`);
and the uses of uninitialised bytes of the `seeded` allocations (`unwritten.py`'s reader run),
kept apart from the findings. -/
structure Hz where
  track : Std.HashMap Nat Nat := {}
  masks : Std.HashMap (Nat × Nat) ByteArray := {}
  seeded : Std.HashSet Nat := {}
  uses : Array Fnd := #[]
  /-- Parallel TG mode: log `(alloc, kind, off, n, bit)` instead of allocating whole-buffer masks. -/
  log : Option (Array (Nat × Nat × Nat × Nat × UInt8)) := none
  deriving Inhabited

/-- Page size of `DevOv` (parallel threadgroup mode). -/
def devOvPage : Nat := 4096

/-- Per-threadgroup device memory overlay over read-only `Mem` (parallel TG mode). -/
structure DevOv where
  tgIds : Std.HashSet Nat := {}
  pages : Std.HashMap (Nat × Nat) (ByteArray × ByteArray) := {}
  reads : Array (Nat × Nat × Nat) := #[]
  writes : Array (Nat × Nat × Nat) := #[]
  spun : Bool := false
  deriving Inhabited

@[inline] def DevOv.pushRange (rs : Array (Nat × Nat × Nat)) (alloc off n : Nat) :
    Array (Nat × Nat × Nat) :=
  if n == 0 then rs else
  match rs.back? with
  | some (a, lo, len) =>
    if a == alloc && off ≤ lo + len && lo ≤ off + n then
      let lo' := min lo off
      let hi' := max (lo + len) (off + n)
      rs.set! (rs.size - 1) (a, lo', hi' - lo')
    else rs.push (alloc, off, n)
  | none => rs.push (alloc, off, n)

/-- The state of a run: the threadgroup, the byte shadows, the findings so far (one per kind and
line, the first witness), race detection. -/
structure Run where
  ms : MemShs
  found : Std.HashMap (String × Nat) Fnd := {}
  order : Array (String × Nat) := #[]
  races : Bool := true
  exitBeforeBarrier : Bool := true
  reportSuspect : Bool := true
  /-- An upper bound of the bytes the interpreter's may-write taints cover (`Machine.mw_bytes`):
  every writable byte for each write or tainted branch once the may-write fallback is not none
  (before that, the interpreter tainted exact bytes only, which it does not count). -/
  mw : Nat := 0
  nan : Std.HashSet Nat := {}
  rt : Bool := false
  /-- A multi-fill re-run (`Machine.wanted`): the kinds and lines of the DEFINITE findings it
  looks for; it ends when it has seen every one (`done`). -/
  wanted : Array (String × Nat) := #[]
  done : Bool := false
  /-- The may-write fallback so far (`Acc.lvl`). -/
  mwLvl : UInt8 := 0
  /-- The atomic writers by location (`Acc.awr`), the barrier epoch of the threadgroup, and
  whether the static initialisers run (`Machine.run_static_inits`: threadgroup -1). -/
  awr : Std.HashMap (Nat × Nat × Nat) Awr := {}
  epoch : Nat := 0
  epDev : Nat := 0
  epTg : Nat := 0
  init : Bool := false
  /-- Race detection: what it knows of the program, its records (`RaceDet`). -/
  rc : RaceDet.Cfg := {}
  rd : RaceDet.St := {}
  /-- The races of plain loads whose value took the race's shadow: a `race` value's `Bad.loc`
  holds the index (`Machine._race`). -/
  racy : Array RaceDet.Info := #[]
  /-- Threadgroup memory, and the uses of its uninitialised bytes so far: decided at the end of
  the threadgroup, dropped when the bytes raced (`Machine.finalize_uninit`). -/
  tgIds : Std.HashSet Nat := {}
  pending : Array Fnd := #[]
  /-- Threadgroups started so far (`RaceDet.St.tg`). -/
  tgs : Nat := 0
  /-- Allocations holding the bytes of views of one MTLBuffer (`Cfg.view`): the interpreter
  records the accesses of the device view only (`Alloc.trk_r`, `trk_w` are per view), so one
  through a constant pointer there is not recorded. -/
  viewHolders : Std.HashSet Nat := {}
  /-- `Acc.ovf`. -/
  ovf : Array String := #[]
  /-- `alloca`s freed so far by returns, in every thread (`Machine.free_uids`). -/
  frees : Nat := 0
  /-- Per allocation and offset of a 64-bit value, the threads that added to its two words
  (`Machine.emu64`). -/
  emu64 : Std.HashMap (Nat × Nat) (Array (Dim3 × Dim3)) := {}
  /-- The launch made an `oob-write` finding (`loops._oob_write`). -/
  oobw : Bool := false
  /-- The data and byte states of the sparse buffers, by allocation (`Sem.Sparse`; their
  allocations in `Mem` are empty). -/
  sparse : Std.HashMap Nat (Paged × Paged) := {}
  /-- The interpreter stopped the launch here (`StopDispatch`): its reason. -/
  stopped : Option String := none
  /-- The textures' state (`Acc.tex`). -/
  tex : Texture.Dyn := {}
  /-- The inter-dispatch checker's observations (`Hz`); empty in a stage B run. -/
  hz : Hz := {}
  /-- `Acc.dx`. -/
  dx : DiffExec.Probe := {}
  /-- `Acc.tr`. -/
  tr : Option WitTrace := none
  /-- The performance channel's SIMD access counts (`Sem.PerfFacts`); none unless asked. -/
  pf : Option PerfFacts.St := none
  /-- Per-threadgroup device memory overlay (parallel TG mode). -/
  devOv : Option DevOv := none

/-- The interpreter's may-write budget (`MW_BUDGET`): past it, its findings are SUSPECT (an
access-set run says so, `mw_saturated`). -/
def mwBudget : Nat := 2 ^ 28

/-- A race as a finding (`Machine._race`). -/
def raceFnd (i : RaceDet.Info) (definite : Bool) : Fnd :=
  { kind := "race", line := i.line, tg := i.wit.1, lid := i.wit.2, other := some i.other,
    rule := i.rule, definite, race := some i }

/-- `Machine._unbenign`: a race at `line` that is not benign replaces a benign one there. -/
def Run.unbenign (r : Run) (line : Nat) : Run :=
  match r.found.get? ("race", line) with
  | some g =>
    if g.race.any (·.benign) then
      { r with found := r.found.erase ("race", line), order := r.order.filter (· != ("race", line)) }
    else r
  | none => r

/-- `Machine.add_finding`: one finding per kind and line, the first witness; a DEFINITE one
replaces a SUSPECT one; a SUSPECT one is dropped without `report_suspect`. -/
def Run.add1 (r : Run) (f : Fnd) : Run :=
  let r := if f.kind == "race" && !(f.race.any (·.benign)) then r.unbenign f.line else r
  if !f.definite && !r.reportSuspect then r else
  let r := if f.kind == "oob-write" then { r with oobw := true } else r
  let f := if f.mw.isNone then { f with mw := some r.mwLvl } else f
  match r.found.get? (f.kind, f.line) with
  | some g =>
    let g' := if !g.definite && f.definite then f else g
    { r with found := r.found.insert (f.kind, f.line) { g' with count := g.count + 1 } }
  | none => { r with found := r.found.insert (f.kind, f.line) f, order := r.order.push (f.kind, f.line) }

/-- `Run.add1`, and `report_bad` of a racing read's value: nothing when its race is DEFINITE
already, else the race with the use. -/
def Run.add (r : Run) (f : Fnd) : Run :=
  match f.raceUse with
  | some (i, what, ul) =>
    if (r.found.get? ("race", f.line)).any (·.definite) then r else
    match r.racy[i]? with
    | some info =>
      -- SUSPECT when the use depends on unknown data, or with a note (`suspect_note`: a store
      -- to a tensor of unknown extent, `Finder.store`)
      r.add1 { raceFnd { info with suffix := .use what f.useAlloc ul } (f.definite && f.note.isEmpty) with mw := f.mw }
    | none => r
  | none => r.add1 f

/-- A use of an uninitialised read of threadgroup memory (`report_bad`): held until the end of
the threadgroup. -/
def Run.tgUninit (r : Run) (f : Fnd) : Bool :=
  f.kind == "uninit-read" && f.origin.any fun o => o.allocaLine.isNone && r.tgIds.contains o.alloc

/-- `airlean explain`'s trace (`WitTrace`) ends at finding `f` when it is the one it waits
for; `drop`: `f` was made by the thread's pending step (else outside an instruction: at a
barrier or the end of the threadgroup), which then stays out of the trace. -/
def Run.traced (r : Run) (f : Fnd) (drop : Bool) : Run :=
  match r.tr with
  | some w => if w.stops f.kind f.line f.tg f.lid then { r with tr := some (w.found drop) } else r
  | none => r

/-- Add findings. Past the interpreter's may-write budget (`mw`, an upper bound of its) the
interpreter stops tainting and makes its DEFINITE findings SUSPECT; the finder taints on, so
its findings keep the monitor's tiers. -/
def Run.addAll (r : Run) (fs : Array Fnd) (defer : Bool := true) (drop : Bool := true) :
    Except String Run :=
  -- a use of a seeded byte is the inter-dispatch checker's (`Hz.uses`), not a finding
  let (uses, fs) := if r.hz.seeded.isEmpty then (#[], fs) else fs.partition fun f =>
    f.kind == "uninit-read" && f.origin.any (r.hz.seeded.contains ·.alloc)
  let r := if uses.isEmpty then r else { r with hz := { r.hz with uses := r.hz.uses ++ uses } }
  let r := fs.foldl (fun r f => if defer && r.tgUninit f then { r with pending := r.pending.push f }
    else (r.add f).traced f drop) r
  .ok { r with done := !r.wanted.isEmpty &&
    r.wanted.all (fun k => (r.found.get? k).any (·.definite)) || r.tr.any (·.hit) }

/-- A new threadgroup of `n` threads. -/
def Run.startTg (r : Run) (n : Nat) : Run :=
  { r with rd := r.rd.start r.tgs n, tgs := r.tgs + 1, pending := #[], epDev := 0, epTg := 0 }

/-- A parked threadgroup's part of the run (`TGState`): its race records and clocks, barrier
interval, held uses of uninitialised threadgroup memory and the byte shadows of its threadgroup
memory `ids`. -/
structure TgPart where
  rd : RaceDet.St
  epoch : Nat
  epDev : Nat := 0
  epTg : Nat := 0
  pending : Array Fnd
  sh : Array (Nat × MemSh × AddrSpace)

def Run.park (r : Run) (ids : Array Nat) : TgPart :=
  { rd := r.rd, epoch := r.epoch, epDev := r.epDev, epTg := r.epTg, pending := r.pending,
    sh := ids.filterMap fun id => (r.ms.get? id).map (id, ·) }

/-- Resume a parked threadgroup: its part, the launch's records and clocks of now. -/
def Run.unpark (r : Run) (p : TgPart) : Run :=
  let d := p.rd
  { r with epoch := p.epoch, epDev := p.epDev, epTg := p.epTg, pending := p.pending,
           ms := p.sh.foldl (fun ms (id, x) => ms.insert id x) r.ms,
           rd := { r.rd with tgm := d.tgm, tg := d.tg, epoch := d.epoch, phase := d.phase,
                             fired := d.fired, raced := d.raced, ww := d.ww, wwAt := d.wwAt,
                             syncTaintTg := d.syncTaintTg, hb := d.hb, mep1 := d.mep1,
                             mep3 := d.mep3 } }

/-- The end of a barrier interval: its write/write races (`Machine.flush_ww`). -/
def Run.flush (r : Run) : Except String Run := do
  let (rd, outs) ← RaceDet.St.flushWW r.rc r.rd
  { r with rd }.addAll (outs.map fun (o : RaceDet.Out) => raceFnd o.info o.definite) (drop := false)

/-- The end of the threadgroup: the uses of uninitialised threadgroup memory whose bytes did not
race (`Machine.finalize_uninit`), with the may-write fallback of now. -/
def Run.finalize (r : Run) : Except String Run :=
  let keep := r.pending.filter fun f => match f.origin with
    | some o => !(0 ≤ o.off && r.rd.hit o.alloc o.off.toNat o.bytes)
    | none => true
  { r with pending := #[] }.addAll (keep.map fun (f : Fnd) => { f with mw := none }) (defer := false)
    (drop := false)

/-- `AccessMachine.rec`: an access of `n` bytes at `l` of a tracked allocation into `Hz.masks`
(`taint`: its address or path is not exact). An access through the constant view of an
MTLBuffer is not recorded: the interpreter tracks the device view alone. -/
def Run.hzRec (r : Run) (l : Loc) (n : Nat) (write atomic taint : Bool) : Run :=
  match r.hz.track.get? l.alloc with
  | none => r
  | some size =>
    if n == 0 || (l.space == 2 && r.viewHolders.contains l.alloc) then r else
    let kind := if atomic then 2 else if write then 1 else 0
    let bit : UInt8 := if taint then 2 else 1
    match r.hz.log with
    | some entries =>
      let (hz, r) := (r.hz, { r with hz := {} })
      let hz := { hz with log := none }
      { r with hz := { hz with log := some (entries.push (l.alloc, kind, l.off, n, bit)) } }
    | none =>
      let key := (l.alloc, kind)
      -- (the masks are taken out of the run first, to be updated in place)
      let (hz, r) := (r.hz, { r with hz := {} })
      let (ms, hz) := (hz.masks, { hz with masks := {} })
      let m := (ms.get? key).getD (Shadow.fillBytes 0 size)
      let ms := ms.erase key
      let m := Shadow.setBytes m l.off (l.off + n) 0xFF bit
      { r with hz := { hz with masks := ms.insert key m } }

/-- Record a plain access of a tracked device or threadgroup allocation for `PerfFacts`. -/
@[inline] def Run.pfRec (r : Run) (s : FT) (l : Loc) (n : Nat) (write atomic trk : Bool) (line : Nat) : Run :=
  match r.pf with
  | some pf =>
    if atomic || n == 0 || r.init || !trk || !(l.space == 1 || l.space == 3) then r else
    -- (taken out of the run first, to be updated in place)
    let r := { r with pf := none }
    let ctx := s.g.t.ctx
    let lin := ctx.tg.x + ctx.tgs.x * (ctx.tg.y + ctx.tgs.y * ctx.tg.z)
    let w := ctx.simdWidth
    { r with pf := some (pf.record lin (ctx.tidx / w) r.epoch line (ctx.tidx % w) write
                           { space := l.space, alloc := l.alloc, off := l.off, n, taint := s.rtaint }) }
  | none => r

/-- Taint the loaded value of a plain load that encountered a SUSPECT race (e.g. an intra-SIMD-group
or weakly-ordered race): its bits may differ on the GPU under warp-synchronous or hardware
scheduling, so downstream faults derived from it must not stay DEFINITE. -/
def taintSuspect (s : FT) (elem : Option Nat) (d : Nat) (whole sh : Shd) (flag : Bool) : FT :=
  if !flag then s else
  let sh' := sh.approx
  let sh' := match elem, whole with
    | some k, .many xs => .many (xs.setIfInBounds k sh')
    | _, _ => sh'
  { s with sh := { s.sh with regs := s.sh.regs.setIfInBounds d sh' } }

/-- `Machine.rec` of thread `j`'s access of `n` bytes at `l` (`s`: the thread; `m`: the memory
after the access): the races it makes are reported (`Machine._race`); a plain load's value takes
the shadow of its first DEFINITE race when it holds no poison-like value, and the race is
SUSPECT until that value reaches a use (`Run.add`). -/
def Run.access (r : Run) (j : Nat) (s : FT) (l : Loc) (n : Nat) (write atomic : Bool) (line : Nat)
    (m : Mem) : Except String (Run × FT) := do
  let r := r.hzRec l n write atomic s.rtaint
  if s.quiet then return (r, { s with quiet := false, via := none })
  -- a race names the view the access went through, at the word's offset there (`Machine._race`)
  let via := s.via.filter fun (_, h, _) => h == l.alloc
  let s := { s with via := none }
  let trk := if atomic then r.rc.trkW.contains l.alloc || r.rc.trkR.contains l.alloc
    else if write then r.rc.trkW.contains l.alloc else r.rc.trkR.contains l.alloc
  let r := r.pfRec s l n write atomic trk line
  if !r.races || n == 0 || l.space > 3 || !trk || (l.space == 2 && r.viewHolders.contains l.alloc) then
    return (r, s)
  let ctx := s.g.t.ctx
  -- an element of a `simdgroup_matrix` load (`intrinsics._simdgroup_matrix`, `load_slow`): a plain
  -- load whose element of the result takes the race's shadow
  let elem : Option Nat := match s.g.stage with
    | .mload _ _ _ _ got => if write || atomic then none else some got.size
    | _ => none
  let plain := !write && !atomic && (s.plain || elem.isSome)
  let scope : Nat := if atomic then
      match s.pendAt with
      | some p => if p.sem.2.2.2 then 2 else p.sem.2.1
      | none => 2
    else 2
  let a : RaceDet.Access := { th := j, wit := (ctx.tg, ctx.lid), write, atomic, line,
                              taint := s.rtaint, plain, view := via.map fun (v, _, at_) => (v, at_),
                              off := l.off, size := n, scope }
  let data := ((m.get? l.alloc).map (·.data)).getD .empty
  let sp := r.sparse.get? l.alloc
  let byte (i : Nat) : UInt8 := match sp with
    | some (d, _) => d.get i
    | none => match r.devOv with
      | some ov => match ov.pages.get? (l.alloc, i / devOvPage) with
        | some (dp, _) => dp[i % devOvPage]?.getD 0
        | none => data[i]?.getD 0
      | none => data[i]?.getD 0
  let snapOf (w : Nat) : UInt32 :=
    let base := w * 4
    (byte base).toUInt32 ||| ((byte (base + 1)).toUInt32 <<< 8) |||
    ((byte (base + 2)).toUInt32 <<< 16) ||| ((byte (base + 3)).toUInt32 <<< 24)
  -- the race records are taken out of the run, to be updated in place (a shared table would be
  -- copied at each access: quadratic over the threadgroups of an access-set run)
  let rd0 := r.rd
  let r := { r with rd := {} }
  let (rd, outs) ← RaceDet.access r.rc rd0 a l.space l.alloc l.off n snapOf
  -- the expected value of an `air.atomic` compare-exchange in threadgroup memory, read before
  -- and written back after it (`load_slow`, `store_slow` with its own taint): not mirrored
  if !atomic && !outs.isEmpty && (s.pendAt.isSome || s.g.stage matches .back .. || s.g.stage matches .backF ..) then
    throw s!"a race on a compare-exchange's expected value at line {line}"
  if s.tens && !outs.isEmpty then throw s!"a race on a tensor operation's access at line {line}"
  let mut r := { r with rd }
  let mut racy : Option Nat := none
  let d := s.g.t.pending
  let whole := s.sh.regs.getD d .exact
  let sh := match elem with
    | some k => whole.get k
    | none => whole
  for o in outs do
    if o.deferrable && o.definite && sh.summary.bad.isNone then
      -- SUSPECT while the value reaches no use, unless the race at this line is DEFINITE already
      let f := if (r.found.get? ("race", line)).any (·.definite) then raceFnd o.info true
        else raceFnd { o.info with suffix := .unused } false
      r ← r.addAll #[f]
      if racy.isNone then
        racy := some r.racy.size
        r := { r with racy := r.racy.push o.info }
    else r ← r.addAll #[raceFnd o.info o.definite]
  match racy with
  | some i =>
    -- `_racy_shadow`: the race, tainted where the value was not exact
    let b : Bad := { kind := .race, line, loc := some (i, 0, 0) }
    let sh' := sh.map (racySh b)
    let sh' ← match elem, whole with
      | some k, .many xs => pure (.many (xs.setIfInBounds k sh'))
      | some _, _ => throw s!"a simdgroup_matrix load at line {line} without its elements"
      | none, _ => pure sh'
    return (r, { s with sh := { s.sh with regs := s.sh.regs.setIfInBounds d sh' } })
  | none =>
    let suspectRace := !write && !atomic && outs.any fun o => !o.definite
    return (r, taintSuspect s elem d whole sh suspectRace)

abbrev GSt := Group.St FT Mem

/-- An access of `n` bytes at `l` of a sparse buffer (`Sem.Sparse`, an allocation of
`Run.sparse`): its pages filled first, as the interpreter's `touch` (the shadow's too: they count
the pages filled), then `Concrete.bytes`' load (`bs = none`) or store on them. Too many pages
filled is the interpreter's "buffer too large". -/
def Run.sparseAccess (r : Run) (l : Loc) (n : Nat) (bs : Option ByteArray) :
    Except String (Run × ByteArray) :=
  -- (the pages are taken out of the run first, to be updated in place)
  let (sp, r) := (r.sparse, { r with sparse := {} })
  let (d, s) := sp.getD l.alloc default
  let sp := sp.erase l.alloc
  let ms := r.ms.modify l.alloc fun (c, a) => (c.setRange l.off (l.off + n) 0xFF 0, a)
  let over := match ms.get? l.alloc with
    | some (c, _) => c.pg.any (·.over)
    | none => true
  if over = true then .error "buffer too large: the pages of a sparse buffer it touches" else
  if l.off + n > d.size then .error "sparse buffer access out of bounds" else
  let (d, s) := (Sparse.touch d l.off n, Sparse.touch s l.off n)
  match bs with
  | none => .ok ({ r with ms, sparse := sp.insert l.alloc (d, s) }, Sparse.load d s l.off n)
  | some bs =>
    let (d, s) := Sparse.store d s l.off bs (4 ≤ l.space)
    .ok ({ r with ms, sparse := sp.insert l.alloc (d, s) }, .empty)

/-- Record a clamped device-memory read window `[lo, min hi size)` in `devOv.reads`
(parallel TG conflict detection for neighbor-byte probes such as `nanBits`). -/
def Run.recordDevRead (r : Run) (m : Mem) (alloc lo hi : Nat) : Run :=
  match r.devOv with
  | some ov =>
    if ov.tgIds.contains alloc then r
    else
      let sz := ((m.get? alloc).map (·.data.size)).getD 0
      let hi' := min hi sz
      if lo < hi' then
        let r0 := { r with devOv := none }
        let ⟨tgIds, pages, reads, writes, spun⟩ := ov
        { r0 with devOv := some ⟨tgIds, pages, DevOv.pushRange reads alloc lo (hi' - lo), writes, spun⟩ }
      else r
  | none => r

/-- A load of shared memory: a sparse buffer's pages (`Run.sparseAccess`), else `Concrete.bytes`
(`why`: the reason a fault there gives). -/
def Run.memLoad (r : Run) (m : Mem) (l : Loc) (n : Nat) (why : Fault → String) :
    Except String (Run × ByteArray) :=
  if r.sparse.contains l.alloc then r.sparseAccess l n none
  else match r.devOv with
  | some ov =>
    if ov.tgIds.contains l.alloc then
      match Concrete.bytes.load m l n with
      | .ok bs => .ok (r, bs)
      | .error f => .error (why f)
    else match m.access ⟨l.alloc, l.off⟩ n false with
      | .error f => .error (why f)
      | .ok (k, o) =>
        let r0 := { r with devOv := none }
        let ⟨tgIds, pages, reads, writes, spun⟩ := ov
        let reads := DevOv.pushRange reads l.alloc o n
        let a := m.allocs[k]!
        if n == 0 || pages.isEmpty then
          let d := a.data.extract o (o + n)
          let bs := if Concrete.allInit a.state o n then d else d ++ a.state.extract o (o + n)
          .ok ({ r0 with devOv := some ⟨tgIds, pages, reads, writes, spun⟩ }, bs)
        else
          let p0 := o / devOvPage
          let p1 := (o + n - 1) / devOvPage
          let hasOv := Id.run do
            for p in [p0 : p1 + 1] do
              if pages.contains (l.alloc, p) then return true
            return false
          let bs := if !hasOv then
              let d := a.data.extract o (o + n)
              if Concrete.allInit a.state o n then d else d ++ a.state.extract o (o + n)
            else Id.run do
              let mut d := ByteArray.emptyWithCapacity n
              let mut s := ByteArray.emptyWithCapacity n
              let mut initAll := true
              for p in [p0 : p1 + 1] do
                let pLo := p * devOvPage
                let segLo := max o pLo
                let segHi := min (o + n) (pLo + devOvPage)
                let len := segHi - segLo
                let (dp, sp, off0) := match pages.get? (l.alloc, p) with
                  | some (dp, sp) => (dp, sp, segLo - pLo)
                  | none => (a.data, a.state, segLo)
                d := d ++ dp.extract off0 (off0 + len)
                if initAll && !Concrete.allInit sp off0 len then initAll := false
                s := s ++ sp.extract off0 (off0 + len)
              return if initAll then d else d ++ s
          .ok ({ r0 with devOv := some ⟨tgIds, pages, reads, writes, spun⟩ }, bs)
  | none => match Concrete.bytes.load m l n with
    | .ok bs => .ok (r, bs)
    | .error f => .error (why f)

/-- A store to shared memory, as `Run.memLoad`. -/
def Run.memStore (r : Run) (m : Mem) (l : Loc) (bs : ByteArray) (why : Fault → String) :
    Except String (Run × Mem) :=
  if r.sparse.contains l.alloc then (fun (r, _) => (r, m)) <$> r.sparseAccess l bs.size (some bs)
  else match r.devOv with
  | some ov =>
    if ov.tgIds.contains l.alloc then
      match Concrete.bytes.store m l bs with
      | .ok m => .ok (r, m)
      | .error f => .error (why f)
    else match m.access ⟨l.alloc, l.off⟩ bs.size true with
      | .error f => .error (why f)
      | .ok (k, o) =>
        if bs.size == 0 then .ok (r, m) else
        let a := m.allocs[k]!
        let r0 := { r with devOv := none }
        let ⟨tgIds, pages, reads, writes, spun⟩ := ov
        let writes := DevOv.pushRange writes l.alloc o bs.size
        let pages := Id.run do
          let mut pages := pages
          let p0 := o / devOvPage
          let p1 := (o + bs.size - 1) / devOvPage
          for p in [p0 : p1 + 1] do
            let pLo := p * devOvPage
            let pHi := min (pLo + devOvPage) a.data.size
            let segLo := max o pLo
            let segHi := min (o + bs.size) pHi
            let dstOff := segLo - pLo
            let srcOff := segLo - o
            let len := segHi - segLo
            let (dp, sp) := match pages.get? (l.alloc, p) with
              | some pair => pair
              | none => (a.data.extract pLo pHi, a.state.extract pLo pHi)
            pages := pages.erase (l.alloc, p)
            let (dp, sp) := if 4 ≤ l.space then
                (dp, bs.copySlice srcOff sp dstOff len)
              else
                (bs.copySlice srcOff dp dstOff len, fill sp dstOff stInit len)
            pages := pages.insert (l.alloc, p) (dp, sp)
          return pages
        .ok ({ r0 with devOv := some ⟨tgIds, pages, reads, writes, spun⟩ }, m)
  | none => match Concrete.bytes.store m l bs with
    | .ok m => .ok (r, m)
    | .error f => .error (why f)

section
variable (c : Cfg)

/-- A tensor operation's state (`Tensor.Port`): the threads it involves by index, the run, shared
memory, and what the threads collect. -/
structure TS where
  fts : Std.HashMap Nat FT
  r : Run
  mem : Mem
  acc : Acc

def tlift {α : Type} : Except String α → Tensor.TM TS α
  | .ok a => pure a
  | .error w => throw (.fallback w)

/-- A pointer to shared allocation `q` in the allocation's address space (`Tensor.ptrAt` makes
global ones; a global of address space 0 is reached as device memory, which no race check
tracks). -/
def sharedAt (q : Ptr) : Val :=
  .ptr (match (c.shared.get? q.alloc).map (·.space) with
    | some 0 | none => 1
    | some sp => sp) q

/-- Is `q` thread memory of `ft` (else shared memory)? -/
def privOf (ft : FT) (q : Ptr) : Bool :=
  ft.g.pm.base ≤ q.alloc && q.alloc < ft.g.pm.base + Concrete.privMax

/-- Store a list of shared-memory byte slices for a tensor store (`tport.st`). -/
@[inline] def tportStores (j line : Nat) (ft : FT) : List (Loc × ByteArray) → TS → Tensor.TM TS TS
  | [], s => pure s
  | (l, bs) :: rest, s => do
    let (r, m) ← tlift (s.r.memStore s.mem l bs faultText)
    let (r, ft') ← tlift (r.access j (s.fts.getD j ft) l bs.size true false line m)
    tportStores j line ft rest { s with mem := m, r, fts := s.fts.insert j ft' }

/-- The finder's memory for tensor operations: `load_slow` and `store_slow` with alignment 1.
Thread memory through exact addresses (else the run falls back); shared memory as a
`simdgroup_matrix` element's (`elemLoad`, `elemStore`), whose misaligned finding alignment 1
never makes. -/
def tport : Tensor.Port TS where
  nax := c.nax
  naxCoopVerified := c.naxCoopVerified
  naxConvVerified := c.naxConvVerified
  ld j line p sp ty := do
    let s ← get
    let some ft := s.fts.get? j | Tensor.fb "a tensor operation's thread"
    let .ptr _ q := p | Tensor.fb s!"a tensor address at line {line}"
    let n := c.cd.size ty
    if privOf ft q then
      if Tensor.isSet sp then Tensor.fb s!"a tensor access of thread memory through an inexact address at line {line}"
      if nanLoad c.env.layout s.acc ty p then Tensor.fb s!"load of NaN bits at line {line}"
      let v ← match c.ops.load ft.g.pm ty (.ptr 0 q) none with
        | .ok v => pure v
        | .error f => Tensor.fb s!"a tensor access of thread memory at line {line}: {faultText f}"
      let (some lt, some (cell, _)) := (ltree c.env.layout 64 ty 0, s.r.ms.get? q.alloc)
        | Tensor.fb s!"a tensor access of thread memory at line {line}"
      let sh := (loadSh cell q.alloc q.off.toNat line lt).summary
      if sh.bad.isSome then Tensor.fb s!"a poison-like tensor element at line {line}"
      if !s.acc.rt then set { s with acc := { s.acc with rt := readsTainted s.r.ms q.alloc q.off n } }
      pure (v, sh)
    else
      let k := s.acc.fs.size
      let p := sharedAt c q
      let (ft, acc, shd, l?) ← tlift (elemLoad c ft sp ty p line s.r.ms s.acc)
      if (acc.fs.extract k acc.fs.size).any (·.rule == "misaligned") then
        Tensor.fb s!"a misaligned tensor access at line {line}"
      let sh := shd.summary
      if sh.bad.isSome then Tensor.fb s!"a poison-like tensor element at line {line}"
      match l? with
      | none =>
        set { s with acc, fts := s.fts.insert j ft }
        pure (← tlift ((c.zero ty).mapError faultText), sh)
      | some l =>
        let (r, bs) ← tlift (s.r.memLoad s.mem l n faultText)
        let v ← tlift ((c.cd.dec ty bs).mapError faultText)
        let (r, ft) ← tlift (r.access j ft l n false false line s.mem)
        set { s with acc, r, fts := s.fts.insert j ft }
        pure (v, sh)
  st j line p sp ty v sv := do
    let s ← get
    let some ft := s.fts.get? j | Tensor.fb "a tensor operation's thread"
    let .ptr _ q := p | Tensor.fb s!"a tensor address at line {line}"
    if Tensor.isSet sp then Tensor.fb s!"a tensor store through an inexact address at line {line}"
    if privOf ft q then
      let pm ← match c.ops.store ft.g.pm ty v (.ptr 0 q) none with
        | .ok pm => pure pm
        | .error f => Tensor.fb s!"a tensor access of thread memory at line {line}: {faultText f}"
      let (some lt, some _) := (ltree c.env.layout 64 ty 0, s.r.ms.get? q.alloc)
        | Tensor.fb s!"a tensor access of thread memory at line {line}"
      let r := s.r
      let ms := r.ms
      let s := { s with r := { r with ms := {} } }
      let ms := ms.modify q.alloc fun (cell, sp') =>
        (storeSh (writeSh ft.sh.path (.one sv)) q.off.toNat cell lt, sp')
      set { s with fts := s.fts.insert j { ft with g := { ft.g with pm } }, r := { s.r with ms },
                   acc := nanStore s.acc v p }
    else
      let k := s.acc.fs.size
      let p := sharedAt c q
      let (ms, acc, ss?) ← tlift (elemStore c ft sp (.const unset) ty v (.one sv) p line s.r.ms s.acc)
      if (acc.fs.extract k acc.fs.size).any (·.rule == "misaligned") then
        Tensor.fb s!"a misaligned tensor access at line {line}"
      let s ← tportStores j line ft (ss?.getD []) { s with r := { s.r with ms }, acc }
      set s
  edge j line what := do
    let s ← get
    let ctx := ((s.fts.get? j).map (·.g.t.ctx)).getD default
    let f : Fnd := { kind := "oob-write", line, tg := ctx.tg, lid := ctx.lid, rule := "",
                     definite := false, note := what }
    set { s with acc := { s.acc with fs := s.acc.fs.push f } }

/-- The state for a tensor operation of threads `fts` (`act`'s `run` collects the same). -/
def tstate (st : GSt) (r : Run) (fts : Std.HashMap Nat FT) : TS :=
  { fts, r, mem := st.mem,
    acc := { nan := r.nan, rt := r.rt, lvl := r.mwLvl, awr := r.awr, ovf := r.ovf, frees := r.frees,
             emu64 := r.emu64, oobw := r.oobw, tex := r.tex,
             lin := if r.init then 0 else st.tg + 1, epoch := r.epoch,
             epDev := r.epDev, epTg := r.epTg } }

/-- The run after a tensor operation's state `ts`: what it collected (as `act`'s `run`), and the
interpreter's stop (`Tensor.Err.stop`). -/
def tdone (ts : TS) (stop : Option String) : Except String Run := do
  let acc := ts.acc.stamp 0
  if acc.mw != 0 then throw "a tensor operation's write through an inexact address"
  let r := { ts.r with nan := acc.nan, rt := ts.r.rt || acc.rt, mwLvl := acc.lvl, awr := acc.awr,
                       ovf := acc.ovf, frees := acc.frees, emu64 := acc.emu64, oobw := acc.oobw,
                       tex := acc.tex }
  let r ← r.addAll acc.fs
  pure (match stop with
    | some w => { r with stopped := some ("tensor operation: " ++ w), done := true }
    | none => r)

/-- The thread past the call at its pc, with result `v` (shadow `sh`). -/
def tpast (ft : FT) (v : Option (Val × Sh)) (step : Bool := true) : FT :=
  let ins := insAt c ft.g.t
  let ft := skip ft ins (v.map (·.1)) (.one ((v.map (·.2)).getD {}))
  let n := if step then 1 else 0
  { ft with tens := false, g := { ft.g with t := { ft.g.t with steps := ft.g.t.steps + n } } }

/-- The thread stopped by the interpreter: without the steps since its release (`seg`). -/
def unseg (ft : FT) : FT := { ft with g := { ft.g with t := { ft.g.t with steps := ft.seg } } }

/-- The arguments of the call at the thread's pc and their shadows. -/
def targs (ft : FT) : Array Val × Array Sh × Ty × String :=
  match (insAt c ft.g.t).op with
  | .ext name rty as => (as.map (fetch ft.g.t.regs), as.map fun o => (shOf ft.sh.regs o).summary, rty, name)
  | _ => (#[], #[], .void, "")

/-- Thread `j` runs the tensor operation at its pc (`tensorGo`): the thread after it, the state
and the run. -/
def tensorStep (st : GSt) (r : Run) (j : Nat) (s : FT) : Except String (FT × GSt × Run) := do
  let (args, shs, rty, name) := targs c s
  let ctx := s.g.t.ctx
  let call : Tensor.Call := { name, args, shs, rty, lane := ctx.tidx % Tensor.SIMD,
                              tidx := ctx.tidx, line := (insAt c s.g.t).line }
  match (Tensor.anyCall (tport c) j call).run (tstate st r (({} : Std.HashMap Nat FT).insert j s)) with
  | .ok v ts => pure (tpast c (ts.fts.getD j s) v, { st with mem := ts.mem }, ← tdone ts none)
  | .error (.fallback w) _ => throw w
  | .error (.stop w) ts => pure (unseg (ts.fts.getD j s), { st with mem := ts.mem }, ← tdone ts (some w))

/-- Does the thread wait at a `run` of the whole threadgroup (`tgcoll`: `convolution2d`, or
`matmul2d` over more than one SIMD group)? -/
def wholeRun (s : FT) : Bool :=
  let (args, _, _, name) := targs c s
  name.startsWith (Tensor.CONV ++ "run_") || !(Tensor.runScopeArg? name args matches some (.int _ 32))

/-- `_uniform`: the stop of a `run` at `site` that threads `js` of its scope `scope` entered,
when not all did. -/
def tensorUniform (st : GSt) (r : Run) (js scope : List Nat) (site : Nat) :
    Except String (Option Run) := do
  let out := scope.filter (!js.contains ·)
  if out.isEmpty then return none
  let away := out.filter (!st.ths[·]!.isDone)
  if away.any (st.ths[·]! matches .spin ..) then
    return some { r with stopped := some s!"tensor operation: run while a thread of its scope spin-waits (line {site})", done := true }
  if scope.any (st.ths[·]!.state.sh.path.high) then
    throw s!"a tensor run at line {site} entered by part of its scope on a tainted path"
  let o := (away ++ out).head!
  let wl := match st.ths[o]! with
    | .coll l .. | .barrier l .. => l
    | _ => 0
  let (t0, to) := (st.ths[js.head!]!.state.g.t.ctx, st.ths[o]!.state.g.t.ctx)
  let f : Fnd := { kind := "barrier-divergence", line := site, tg := t0.tg, lid := t0.lid,
                   other := some (to.tg, to.lid), rule := "tensor-op-uniform",
                   definite := !away.isEmpty,
                   sizes := [js.length, scope.length, out.length - away.length,
                             if away.isEmpty then 0 else wl] }
  let r ← r.addAll #[f]
  return some { r with stopped := some s!"tensor operation: run entered by part of its execution scope (line {site})", done := true }

/-- Post-processing after `Tensor.runConv` / `Tensor.runMatmul` finishes (`tensorRun`). -/
@[inline] def tensorRunPost (st : GSt) (js : List Nat) :
    EStateM.Result Tensor.Err TS Unit → Except String (GSt × Run)
  | .error (.fallback w) _ => throw w
  | .error (.stop w) ts => do return ({ st with mem := ts.mem }, ← tdone ts (some w))
  | .ok () ts => do
    let mut r' ← tdone ts none
    let mut ths := st.ths
    for j in js do
      ths := ths.set! j (lazyNext { tpast c (ts.fts.getD j default) none false with lazy := true })
    for g in (js.map (· / SIMD)).eraseDups do
      let mask := js.foldl (fun (m : UInt32) j =>
        if j / SIMD == g then m ||| (1 <<< (j % SIMD).toUInt32) else m) 0
      r' := { r' with rd := r'.rd.collective g mask }
    return ({ st with ths, mem := ts.mem, cur := 0 }, r')

/-- Threads `js` run the tensor `run` they wait at (`site`, `fire_collective`) and continue past
it; their SIMD groups take their next phase. -/
def tensorRun (st : GSt) (r : Run) (js : List Nat) (site : Nat) : Except String (GSt × Run) := do
  let fts := js.foldl (fun m j => m.insert j st.ths[j]!.state) ({} : Std.HashMap Nat FT)
  let ls := js.toArray.map fun j =>
    let s := st.ths[j]!.state
    let (args, shs, _, _) := targs c s
    ({ j, lane := s.g.t.ctx.tidx % SIMD, tidx := s.g.t.ctx.tidx, args, shs } : Tensor.Lane)
  let (_, _, _, name) := targs c st.ths[js.head!]!.state
  let nargs := ls[0]!.args.size
  let run : Tensor.TM TS Unit ← match Tensor.convRun? name nargs, Tensor.runSlots name nargs with
    | some (ta, tw, td, coop), _ => pure (Tensor.runConv (tport c) ta tw td coop site ls)
    | none, some (ops, slots, v2) => pure (Tensor.runMatmul (tport c) ops slots v2 site ls)
    | none, none => throw s!"tensor run {name}"
  tensorRunPost c st js (run.run (tstate st r fts))

/-- Tensor `run`s when no thread can run (`Machine.run_tg`): each SIMD group whose best
collective site is a SIMD-group `run` runs it (step 1); when only threadgroup `run`s wait, the
threads at the first site run it (step 1b). None when no tensor `run` waits. Another kind of
collective in the same round falls back (the interpreter fires the groups in order). -/
def tensorFire (st : GSt) (r : Run) : Except String (Option (GSt × Run)) := do
  let n := st.ths.size
  let colls := (List.range n).filter (st.ths[·]!.isColl)
  let whole := colls.filter fun j => st.ths[j]!.state.tens && wholeRun c st.ths[j]!.state
  if !whole.isEmpty then
    if whole.length != colls.length then
      throw "a threadgroup tensor run while SIMD-group collectives wait"
    let prio (j : Nat) : Nat × Nat := match st.ths[j]! with
      | .coll site p .. => (p, site)
      | _ => (0, 0)
    let first := whole.foldl (fun b j => if (prio j).1 < (prio b).1 then j else b) whole.head!
    let site := (prio first).2
    let js := whole.filter fun j => (prio j).2 == site
    if let some r ← tensorUniform st r js (List.range n) site then return some (st, r)
    return some (← tensorRun c st r js site)
  let mut st := st
  let mut r := r
  let mut any := false
  let mut other := false
  for g in [0:(n + SIMD - 1) / SIMD] do
    let lanes := sgLanes n g
    let some site := bestSite st.ths lanes | continue
    let js := (collLanes st.ths lanes site).map (·.1)
    if !js.all (st.ths[·]!.state.tens) then
      other := true
      continue
    if other then throw "a tensor run and another collective fire in one round"
    any := true
    if let some r' ← tensorUniform st r js lanes site then return some (st, r')
    (st, r) ← tensorRun c st r js site
    if r.done then return some (st, r)
  return if any then some (st, r) else none

/-- Post-processing after `fnext` returns (`actRun`). -/
@[inline] def actRunPost (j : Nat) (st : GSt) (r : Run) (res : Res) : Except String (GSt × Run) := do
  let acc := res.acc.stamp 0
  let r := { r with ms := res.ms, nan := acc.nan, rt := r.rt || acc.rt, mwLvl := acc.lvl, awr := acc.awr, ovf := acc.ovf, frees := acc.frees, emu64 := acc.emu64, tex := acc.tex, dx := acc.dx, tr := acc.tr, mw := r.mw + res.acc.mw * (if res.acc.mw == 0 then 0 else
    res.ms.fold (fun n _ (x : MemSh × AddrSpace) => if x.2 == 2 then n else n + x.1.size) 0) }
  let r := if acc.syncTaint then
      { r with rd := { r.rd with syncTaintTg := r.rd.syncTaintTg || acc.syncTaint,
                                 syncTaintDev := r.rd.syncTaintDev || (r.rc.usesAtomics && acc.syncTaint) } }
    else r
  return ({ st with ths := st.ths.set! j res.y }, ← r.addAll acc.fs)

/-- Resume thread `j` with state `s` after answering its shared request (`act`'s inner `run`). -/
@[inline] def actRun (j : Nat) (s : FT) (st : GSt) (r : Run) : Except String (GSt × Run) :=
  -- the thread and the byte shadows are taken out of the state while the thread runs, so that
  -- the run updates them in place
  let ms := r.ms
  let r := { r with ms := {} }
  let acc0 : Acc := { nan := r.nan, rt := r.rt, lvl := r.mwLvl, awr := r.awr, ovf := r.ovf, frees := r.frees, emu64 := r.emu64, oobw := r.oobw, tex := r.tex, dx := r.dx,
                      lin := if r.init then 0 else st.tg + 1, epoch := r.epoch,
                      epDev := r.epDev, epTg := r.epTg,
                      tr := r.tr.map (·.segment) }
  actRunPost j st r (fnext c { s with lazy := false } ms acc0)

/-- Thread `j` makes its request (`Group.act` with the rows and shadows of this module). -/
def act (st : GSt) (r : Run) (j : Nat) : Except String (GSt × Run) := do
  let run := actRun c j
  let load (r : Run) (m : Mem) (l : Loc) (n : Nat) (why : String) : Except String (Run × ByteArray) :=
    r.memLoad m l n fun _ => why
  let store (r : Run) (m : Mem) (l : Loc) (bs : ByteArray) (why : String) : Except String (Run × Mem) :=
    r.memStore m l bs fun _ => why
  let th := st.ths[j]!
  let st := { st with ths := st.ths.set! j default }
  match th with
  | .fence _ _ _ s =>
    if s.tens then
      let (s, st, r) ← tensorStep c st r j s
      if r.done then return ({ st with ths := st.ths.set! j (.done s) }, r)
      run s { st with cur := j } r
    else
    let r := match s.fence with
      | some sem => { r with rd := r.rd.syncFence j sem }
      | none => r
    run { s with fence := none } { st with cur := j } r
  | .load l n line s k =>
    let (r, bs) ← load r st.mem l n "shared load fault"
    -- non-float bits of a NaN the kernel stored: APPROX (`Machine.load_slow`)
    let (r, s) ← match s.nanLd with
      | none => pure (r, s)
      | some ty =>
        let r := r.recordDevRead st.mem l.alloc (l.off - 3) (l.off + n + 3)
        let s := { s with nanLd := none }
        match nanBits c.env.layout ty l.off fun o =>
            match load r st.mem { l with off := o } 1 "" with
            | .ok (_, b) => b[0]?
            | .error _ => none with
        | none => .error s!"load of NaN bits at line {line}"
        | some false => pure (r, s)
        | some true =>
          let d := s.g.t.pending
          pure (r, { s with sh := { s.sh with regs := s.sh.regs.modify d Shd.approx } })
    let (r, s) ← r.access j s l n false false line st.mem
    run (k s bs) { st with cur := j } r
  | .store l bs line s =>
    let (r, m) ← store r st.mem l bs "shared store fault"
    let (r, s) ← r.access j s l bs.size true false line m
    run s { st with mem := m, cur := j } r
  | .atomic l n upd _ _ line s k =>
    let (r, old) ← load r st.mem l n "atomic fault"
    -- the clocks (`Machine.sync_atomic`), before the access is recorded
    let some p := s.pendAt | .error "an atomic without its operands"
    let kind : RaceDet.AKind := match upd old with
      | none => .load
      | some _ => if p.storeOnly then .store else .rmw
    let key := (if l.space == 3 then r.rd.tg + 1 else 0, l.alloc, l.off)
    let r := { r with rd := r.rd.syncAtomic j key kind p.sem }
    let s := { s with rtaint := p.taint || (kind == .rmw && p.cmpTaint) }
    match upd old with
    | none =>
      let (r, s) ← r.access j s l n false true line st.mem
      run (k s old) { st with cur := j } r
    | some new =>
      if new.size ≠ n then .error "atomic result of another size" else
      let (r, m) ← store r st.mem l new "atomic fault"
      let (r, s) ← r.access j s l n true true line m
      run (k s old) { st with mem := m, cur := j } r
  | .fault (.unsupported w) _ s =>
    if w.startsWith stopMark then
      return ({ st with ths := st.ths.set! j (.done (unseg s)) },
              { r with stopped := some (w.drop stopMark.length).toString, done := true })
    .error w
  | .fault f line _ => .error s!"fault at line {line}: {faultText f}"
  | _ => .error "finder: bad choice"

/-- Lanes that wait at barriers: `Machine.run_tg`'s barrier-divergence check before the barrier
fires (threads at different sites; the first thread of the second group by priority is the
witness, the first of the first group the other thread), and threads that returned while others
wait (`exit_before_barrier`, SUSPECT there: the run falls back). -/
def barrierCheck (st : GSt) (r : Run) : Except String Run := do
  let ths := st.ths
  let waiting := (List.range ths.size).filter fun j => ths[j]!.isBar
  let site (j : Nat) : Nat × Nat := match ths[j]! with
    | .barrier s p _ _ => (s, p)
    | _ => (0, 0)
  let sites := waiting.foldl (fun acc j => if acc.any (·.1 == (site j).1) then acc else acc ++ [site j]) []
  let mut r := r
  if sites.length > 1 then
    let tainted := waiting.any fun j => match ths[j]! with
      | .barrier _ _ _ s => s.barTaint
      | _ => false
    -- by priority, sites of one priority in the order their first threads came (a stable sort)
    let groups := sites.mergeSort fun a b => a.2 ≤ b.2
    let first (s : Nat) := (waiting.find? fun j => (site j).1 == s).getD 0
    let size (s : Nat) := (waiting.filter fun j => (site j).1 == s).length
    match groups with
    | g0 :: g1 :: _ =>
      let t0 := ths[first g0.1]!.state.g.t.ctx
      let t1 := ths[first g1.1]!.state.g.t.ctx
      let f : Fnd := { kind := "barrier-divergence", line := g1.1, tg := t1.tg, lid := t1.lid,
                       other := some (t0.tg, t0.lid), rule := "barrier-divergence",
                       lines := (sites.map (·.1)).mergeSort (· ≤ ·),
                       sizes := [size g0.1, size g1.1, groups.length, g0.1], definite := !tainted }
      r ← r.addAll #[f] (drop := false)
    | _ => pure ()
  -- threads that returned while others wait (SUSPECT: Apple GPUs do not wait for them)
  let gone := (List.range ths.size).filter fun j => ths[j]!.isDone
  match r.exitBeforeBarrier, gone.head?, waiting.head? with
  | true, some g, some w =>
    let tw := ths[w]!.state.g.t.ctx
    let tg := ths[g]!.state.g.t.ctx
    let f : Fnd := { kind := "barrier-divergence", line := (site w).1, tg := tw.tg, lid := tw.lid,
                     other := some (tg.tg, tg.lid), rule := "", definite := false,
                     sizes := [gone.length, waiting.length] }
    r ← r.addAll #[f] (drop := false)
  | _, _, _ => pure ()
  return r

/-- One SIMD group's `simdgroup_barrier` arrival check. -/
def simdBarCheckOne (ths : Array (Group.Yield FT Mem)) (r : Run) (g : Nat) : Except String Run :=
  let lanes := Group.sgLanes ths.size g
  let syncs := lanes.filter fun j => match ths[j]! with
    | .coll _ _ c _ s _ => (match c.kind with | .sync => true | _ => false) && !s.tens
    | _ => false
  if syncs.isEmpty then pure r
  else
    let tainted := lanes.any fun j =>
      let s := ths[j]!.state
      s.barTaint || s.sh.path.high
    let collSites := lanes.foldl (fun (acc : List Nat) j => match ths[j]! with
      | .coll s _ _ _ _ _ => if acc.contains s then acc else acc ++ [s]
      | _ => acc) []
    let other := lanes.find? fun j => match ths[j]! with
      | .done _ | .barrier .. => true
      | _ => false
    let firstSync := syncs[0]!
    let syncSite := match ths[firstSync]! with
      | .coll s _ _ _ _ _ => s
      | _ => 0
    if collSites.length > 1 then
      let otherLane := (lanes.find? fun j => match ths[j]! with
        | .coll s _ _ _ _ _ => s != syncSite
        | _ => false).getD firstSync
      let t1 := ths[firstSync]!.state.g.t.ctx
      let t0 := ths[otherLane]!.state.g.t.ctx
      let f : Fnd := { kind := "barrier-divergence", line := syncSite, tg := t1.tg, lid := t1.lid,
                       other := some (t0.tg, t0.lid), rule := "simdgroup-barrier-divergence",
                       definite := !tainted,
                       lines := collSites.mergeSort (· ≤ ·),
                       sizes := [syncs.length, lanes.length, 1],
                       note := "simdgroup_barrier divergence within SIMD group" }
      r.addAll #[f] (drop := false)
    else if let some oj := other then
      let otherBar := lanes.any fun j => match ths[j]! with
        | .barrier .. => true
        | _ => false
      let t1 := ths[firstSync]!.state.g.t.ctx
      let t0 := ths[oj]!.state.g.t.ctx
      let f : Fnd := { kind := "barrier-divergence", line := syncSite, tg := t1.tg, lid := t1.lid,
                       other := some (t0.tg, t0.lid), rule := "simdgroup-barrier-divergence",
                       definite := otherBar && !tainted,
                       sizes := [syncs.length, lanes.length, 2],
                       note := "partial SIMD-group arrival at simdgroup_barrier" }
      r.addAll #[f] (drop := false)
    else pure r

/-- Per-SIMD-group barrier arrival check (`air.simdgroup.barrier`): if lanes of a single SIMD group
diverge at a `simdgroup_barrier` (reaching different barrier/collective sites, or some lanes exiting
or waiting at a threadgroup barrier while peers wait at `simdgroup_barrier`), emit a
`barrier-divergence` finding (`rule := "simdgroup-barrier-divergence"`, DEFINITE when no lane of
the SIMD group reached its sync or exit on a tainted path). Different SIMD groups diverging from
each other is valid and clean. -/
def simdBarCheck (st : GSt) (r : Run) : Except String Run :=
  (List.range ((st.ths.size + SIMD - 1) / SIMD)).foldlM (simdBarCheckOne st.ths) r

/-- Fire the collective of every SIMD group whose lanes wait at one (`Group.fireRound`), and give
each lane's result its shadow (`CollSh.collShs`, `intrinsics.fire_collective`): the work is in
the SIMD groups that fire. -/
def fireColl (st : GSt) : Except (Group.Stopped FT Mem) GSt := do
  let mut st := st
  for g in [0:(st.ths.size + SIMD - 1) / SIMD] do
    let lanes := Group.sgLanes st.ths.size g
    let some site := Group.bestSite st.ths lanes | continue
    let cs := Group.collLanes st.ths lanes site
    -- each lane's destination register and result shadow, read before the lanes fire (which
    -- then update the threads in place)
    let dsts : Array (Nat × Nat × Shd) := match cs.head? with
      | none => #[]
      | some (_, c, args) =>
        if c.kind matches .sync then #[] else
        let ids := if CollSh.moves c.kind then (CollSh.srcIds cs).toOption.getD #[] else #[]
        -- the result's vector length: the value operand's (`mma`: the accumulator's)
        let vlen := match (args[if c.kind matches .mma _ then 2 else 0]? : Option Val) with
          | some (.vec es) => some es.size
          | _ => none
        let act := cs.foldl (fun a (j, _, _) =>
          let s := st.ths[j]!.state
          a.set! (j % SIMD) (some (s.collIn, s.sh.path.high))) (Array.replicate SIMD none)
        let shs := CollSh.collShs c site vlen act ids
        cs.foldl (fun a (j, _, _) =>
          a.push (j, st.ths[j]!.state.g.t.pending, shs.getD (j % SIMD) .exact)) #[]
    st ← Group.fireSg lazyNext st g
    let mut ths := st.ths
    st := { st with ths := #[] }
    for (j, d, x) in dsts do
      if d == 0 then continue
      let s := ths[j]!.state
      ths := ths.set! j default
      -- stage D: a float sum, product, scan or matrix product (`DiffExec.coll`)
      let (x, s) := match c.dx with
        | some dx =>
          let t := s.g.t
          match DiffExec.coll dx site x (t.regs.getD d default) t.ctx t.steps with
          | (x, some v) => (x, { s with g := { s.g with t := { t with regs := t.regs.setIfInBounds d v } } })
          | (x, none) => (x, s)
        | none => (x, s)
      let s := { s with sh := { s.sh with regs := s.sh.regs.setIfInBounds d (writeSh s.sh.path x) } }
      ths := ths.set! j (lazyNext { s with lazy := true })
    st := { st with ths }
  return st

/-- The lanes of each SIMD group that wait at a collective (bit `i` of entry `g`: thread
`g * SIMD + i`), read before `fireColl` so that it can update the threads in place. -/
def collMasks (st : GSt) : Array UInt32 := Id.run do
  let n := st.ths.size
  let mut out := Array.mkEmpty ((n + SIMD - 1) / SIMD)
  for g in [0:(n + SIMD - 1) / SIMD] do
    let mut m : UInt32 := 0
    for i in [0:SIMD] do
      let k := g * SIMD + i
      if k < n && st.ths[k]!.isColl then m := m ||| (1 <<< i.toUInt32)
    out := out.push m
  return out

/-- The SIMD groups whose collectives fired (`before`: `collMasks` of the state before,
`st'`: the state after) take their next phase (`TGState.next_phase`, with the lanes that took
part). -/
def fired (before : Array UInt32) (st' : GSt) (rd : RaceDet.St) : RaceDet.St := Id.run do
  let mut rd := rd
  for g in [0:before.size] do
    let b := before[g]!
    if b == 0 then continue
    let lanes := (List.range SIMD).foldl (fun (m : UInt32) i =>
      let k := g * SIMD + i
      if (b >>> i.toUInt32) &&& 1 == 1 && !st'.ths[k]!.isColl then m ||| (1 <<< i.toUInt32)
      else m) 0
    if lanes != 0 then rd := rd.collective g lanes
  return rd

/-- How a threadgroup's run ended (`Machine.run_tg`): every thread returned (or the run found
what it looked for, `Run.done`); parked on a spin-wait only another threadgroup can release
(`False`); or thread `j`, a spinner given up on, ran past its spin budget (`_SpinStuck`). -/
inductive TgEnd where
  | done
  | parked
  | stuck (j : Nat)
  /-- Thread `j` ran past its step budget, with the proof of non-termination `p`
  (`Machine._nonterminating`): the launch stops. -/
  | budget (j : Nat) (p : Proof)

/-- Outcome of one move of `runTg`: continue with a new state and run, or stop. -/
inductive TgStep where
  | cont (st : GSt) (r : Run)
  | stop (st : GSt) (r : Run) (e : TgEnd)

/-- Handle a threadgroup state where no thread is free and no spinner woke (`runTgStep`'s idle branch). -/
@[inline] def runTgIdle (st : GSt) (r : Run) : Except String TgStep := do
  if st.ths.any (·.isColl) then
    if let some (st, r) ← tensorFire c st r then
      if r.done then return .stop st r .done
      return .cont st r
    let r ← simdBarCheck st r
    if r.done then return .stop st r .done
    let before := collMasks st
    match fireColl c st with
    | .ok st' => return .cont st' { r with rd := fired before st' r.rd }
    | .error (.fault _ _ _ (.unsupported w), _) => throw w
    | .error (e, _) => throw s!"collective: {repr e}"
  else if st.ths.any (·.isSpin) then return .stop st r .parked
  else if st.ths.all (·.isDone) then
    -- the evaluator's byte states (`Th.uninit`) and the monitor's must agree on where
    -- uninitialised bytes were read
    for y in st.ths do
      if let some l := y.state.g.uninit.find? (!y.state.seen.contains ·) then
        throw s!"uninitialised read at line {l} the monitor did not see"
    return .stop st (← (← r.flush).finalize) .done
  else
    let r ← barrierCheck st r
    if r.done then return .stop st r .done
    let r ← r.flush
    -- the flags of the first waiting thread, and of all (`Machine.barrier_sync`)
    let fl (y : Group.Yield FT Mem) : Nat := match y with
      | .barrier _ _ f _ => f
      | _ => 0
    let waiting := (List.range st.ths.size).filter fun j => st.ths[j]!.isBar
    let flags := (waiting.head?.map fun j => fl st.ths[j]!).getD 0
    let all := waiting.foldl (fun a j => a &&& fl st.ths[j]!) flags
    let rd := r.rd.barrier flags r.rc.usesAtomics waiting all r.rc.strict
    match Group.fireBarrier lazyNext st with
    | .ok st => return .cont st { r with epoch := r.epoch + 1,
                                         epDev := r.epDev + (if all &&& 1 != 0 then 1 else 0),
                                         epTg := r.epTg + (if all &&& 2 != 0 then 1 else 0),
                                         rd,
                                         tex := if all &&& 4 != 0 then r.tex.clearRaces else r.tex }
    | .error (.fault _ _ _ (.unsupported w), _) => throw w
    | .error (e, _) => throw s!"barrier: {repr e}"

/-- One move of a threadgroup's run (`Machine.run_tg`). -/
@[inline] def runTgStep (st : GSt) (r : Run) : Except String TgStep := do
  match Group.firstFrom st.ths st.cur with
  | some j =>
    if let .fault .budget _ s := st.ths[j]! then
      if let some p := s.proof then return .stop st r (.budget j p)
      if s.g.stepCap.isSome && s.g.t.steps < c.cap then return .stop st r (.stuck j)
    let (st, r) ← act c st r j
    if r.done then return .stop st r .done
    return .cont st r
  | none =>
    -- spinners whose polled bytes changed run first (`Group.wake`)
    if let some ov := r.devOv then
      if st.ths.any fun | .spin l .. => !ov.tgIds.contains l.alloc | _ => false then
        return .stop st { r with devOv := some { ov with spun := true } } .parked
    if let some st := Group.wake lazyNext Concrete.bytes st then return .cont st r else
    runTgIdle c st r

/-- Run a threadgroup for at most `fuel` scheduler moves (`Machine.run_tg`), or until it parks. -/
def runTgFuel : Nat → GSt → Run → Except String (GSt × Run × TgEnd)
  | 0, _, _ => throw "threadgroup scheduler fuel exhausted"
  | fuel + 1, st, r => do
    match ← runTgStep c st r with
    | .cont st r => runTgFuel fuel st r
    | .stop st r e => return (st, r, e)

/-- Run a threadgroup to its end (`Machine.run_tg`), or until it parks. -/
def runTg (st : GSt) (r : Run) : Except String (GSt × Run × TgEnd) :=
  runTgFuel c (st.ths.size * (c.cap + 16) + 100000) st r

end

end AIRLean.Sem.Finder
