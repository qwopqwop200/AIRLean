import AIRLean.Sem.Combine
import AIRLean.Access.AccessSets

/-!
# Threadgroup scheduler

Runs the threads of a dispatch (`Machine._run`, `Machine.run_tg`) with an explicit schedule:
sequentially consistent shared memory (`Mem M`), lowest-thread-first default order, SIMD-group
collectives (`Sem.Combine`), threadgroup barriers, spin-wait parking, and an `AccessSets` log.
-/

namespace AIRLean.Sem.Group
open AIRLean.IR AIRLean.Sem
open AIRLean.AccessSets (Kind)

/-- One byte of shared memory: address space (1 device, 2 constant, 3 threadgroup), allocation, offset. -/
structure Loc where
  space : Nat
  alloc : Nat
  off : Nat
  deriving DecidableEq, Repr, Hashable, Inhabited

def Loc.add (l : Loc) (i : Nat) : Loc := { l with off := l.off + i }

/-! ## Threads, memory, log -/

/-- What a thread asks of its threadgroup; continuations receive `(s, answer)` for in-place updates. -/
inductive Yield (σ M : Type) where
  | load (l : Loc) (n : Nat) (line : Nat) (s : σ) (k : σ → ByteArray → σ)
  | store (l : Loc) (bytes : ByteArray) (line : Nat) (s : σ)
  | atomic (l : Loc) (n : Nat) (upd : ByteArray → Option ByteArray) (ord : IR.Ordering)
      (scope : Nat) (line : Nat) (s : σ) (k : σ → ByteArray → σ)
  | fence (flags : Nat) (ord : IR.Ordering) (scope : Nat) (s : σ)
  | coll (site prio : Nat) (c : Coll) (args : Array Val) (s : σ) (k : σ → Out → σ)
  | barrier (site prio flags : Nat) (s : σ)
  | spin (l : Loc) (val : ByteArray) (line : Nat) (s : σ)
  | done (s : σ)
  | fault (f : Fault) (line : Nat) (s : σ)

instance {σ M : Type} [Inhabited σ] : Inhabited (Yield σ M) := ⟨.done default⟩

def Yield.state {σ M : Type} : Yield σ M → σ
  | .load _ _ _ s _ | .store _ _ _ s | .atomic _ _ _ _ _ _ s _ | .fence _ _ _ s | .coll _ _ _ _ s _
  | .barrier _ _ _ s | .spin _ _ _ s | .done s | .fault _ _ s => s

def Yield.runnable {σ M : Type} : Yield σ M → Bool
  | .load .. | .store .. | .atomic .. | .fence .. | .fault .. => true | _ => false

def Yield.isColl {σ M : Type} : Yield σ M → Bool | .coll .. => true | _ => false
def Yield.isDone {σ M : Type} : Yield σ M → Bool | .done _ => true | _ => false
def Yield.isSpin {σ M : Type} : Yield σ M → Bool | .spin .. => true | _ => false

structure Mem (M : Type) where
  load : M → Loc → Nat → R ByteArray
  store : M → Loc → ByteArray → R M

structure Row where
  tg : Nat
  epoch : Nat
  loc : Loc
  size : Nat
  kind : Kind
  val : ByteArray
  thread : Nat

def hex (b : ByteArray) : String :=
  b.foldl (fun s x => (s.push (dig (x >>> 4))).push (dig (x &&& 15))) ""
where dig (d : UInt8) : Char := Char.ofNat (if d < 10 then 48 + d.toNat else 87 + d.toNat)

inductive Note where
  | barrierDivergence (tg epoch : Nat) (sites : List Nat)
  | exitBeforeBarrier (tg epoch exited waiting : Nat)
  | partialColl (tg sg site : Nat)
  deriving Repr, DecidableEq

inductive Choice where | run (t : Nat) | fire (sg : Nat) deriving Repr, DecidableEq

inductive Stop where
  | fault (tg : Nat) (thread : Option Nat) (line : Nat) (f : Fault)
  | badChoice (tg : Nat) (c : Choice)
  deriving Repr

inductive EvKind where | load | store | atomic | barrier deriving Repr, DecidableEq

def EvKind.str : EvKind → String
  | .load => "load" | .store => "store" | .atomic => "atomic" | .barrier => "barrier"

structure Event where
  tg : Nat
  thread : Option Nat
  kind : EvKind
  loc : Loc
  read : ByteArray
  wrote : ByteArray
  line : Nat
  flags : Nat := 3

inductive SyncEv where
  | acc (tg th line : Nat) (loc : Loc) (size : Nat) (write atomic : Bool) (val : ByteArray)
      (ord : IR.Ordering) (scope : Nat) (isRmw : Bool := false)
  | fence (tg th : Nat) (ord : IR.Ordering) (scope : Nat) (flags : Nat := 3)
  | bar (tg : Nat) (flags : Nat := 3) (part : Option (Array Bool) := none)
  | sgBar (tg sg : Nat) (flags : Nat := 3) (isMemBarrier : Bool := true)
      (laneMask : UInt32 := 0xFFFFFFFF)
  deriving Inhabited

structure St (σ M : Type) where
  ths : Array (Yield σ M)
  mem : M
  tg : Nat
  epoch : Nat
  log : Array Row
  notes : Array Note
  syncs : Nat
  cur : Nat
  trace : Array Event := #[]
  traceCap : Nat := 0
  syncTrace : Array SyncEv := #[]

@[inline] def St.sev {σ M : Type} (st : St σ M) (e : SyncEv) (cond : Bool := true) : St σ M :=
  { st with syncTrace := if cond && st.syncTrace.size < st.traceCap then st.syncTrace.push e else st.syncTrace }

@[simp] theorem St.sev_ths {σ M : Type} (st : St σ M) (e : SyncEv) (c : Bool) : (st.sev e c).ths = st.ths := rfl
@[simp] theorem St.sev_mem {σ M : Type} (st : St σ M) (e : SyncEv) (c : Bool) : (st.sev e c).mem = st.mem := rfl
@[simp] theorem St.sev_tg {σ M : Type} (st : St σ M) (e : SyncEv) (c : Bool) : (st.sev e c).tg = st.tg := rfl
@[simp] theorem St.sev_epoch {σ M : Type} (st : St σ M) (e : SyncEv) (c : Bool) : (st.sev e c).epoch = st.epoch := rfl
@[simp] theorem St.sev_log {σ M : Type} (st : St σ M) (e : SyncEv) (c : Bool) : (st.sev e c).log = st.log := rfl
@[simp] theorem St.sev_notes {σ M : Type} (st : St σ M) (e : SyncEv) (c : Bool) : (st.sev e c).notes = st.notes := rfl
@[simp] theorem St.sev_syncs {σ M : Type} (st : St σ M) (e : SyncEv) (c : Bool) : (st.sev e c).syncs = st.syncs := rfl
@[simp] theorem St.sev_cur {σ M : Type} (st : St σ M) (e : SyncEv) (c : Bool) : (st.sev e c).cur = st.cur := rfl
@[simp] theorem St.sev_trace {σ M : Type} (st : St σ M) (e : SyncEv) (c : Bool) : (st.sev e c).trace = st.trace := rfl
@[simp] theorem St.sev_traceCap {σ M : Type} (st : St σ M) (e : SyncEv) (c : Bool) : (st.sev e c).traceCap = st.traceCap := rfl

inductive Move (σ M : Type) where
  | step (st : St σ M) (sch : List Choice)
  | stop (st : St σ M) (finished : Bool)

section Sched
variable {σ M : Type} [Inhabited σ] (next : σ → Yield σ M) (mem : Mem M)

def Yield.answer (a : ByteArray) : Yield σ M → Yield σ M
  | .load _ _ _ s k | .atomic _ _ _ _ _ _ s k => next (k s a)
  | .store _ _ _ s | .fence _ _ _ s => next s
  | y => y

def St.answer (st : St σ M) (j : Nat) (a : ByteArray) : St σ M :=
  { st with ths := st.ths.modify j (Yield.answer next a) }

def St.row (st : St σ M) (j : Nat) (l : Loc) (n : Nat) (k : Kind) (v : ByteArray) : St σ M :=
  { st with log := st.log.push ⟨st.tg, st.epoch, l, n, k, v, j⟩ }

def St.rowA (st : St σ M) (j : Nat) (l : Loc) (n : Nat) (k : Kind) : St σ M :=
  { st with log := st.log.push ⟨st.tg, st.epoch, l, n, k, .empty, j⟩, syncs := st.syncs + 1 }

/-- Store `bs` at `l`, destructuring `st` so `mem` updates in place without RC sharing. -/
def St.store [Inhabited M] (st : St σ M) (l : Loc) (bs : ByteArray) : Except (Fault × St σ M) (St σ M) :=
  match st with
  | ⟨ths, m, tg, epoch, log, notes, syncs, cur, tr, cap, str⟩ =>
    match mem.store m l bs with
    | .ok m => .ok ⟨ths, m, tg, epoch, log, notes, syncs, cur, tr, cap, str⟩
    | .error f => .error (f, ⟨ths, default, tg, epoch, log, notes, syncs, cur, tr, cap, str⟩)

@[inline] def St.ev (st : St σ M) (j : Option Nat) (k : EvKind) (l : Loc) (rd wr : ByteArray)
    (line : Nat) (flags : Nat := 3) : St σ M :=
  { st with trace := if st.trace.size < st.traceCap then st.trace.push ⟨st.tg, j, k, l, rd, wr, line, flags⟩
                     else st.trace }

abbrev Stopped (σ M : Type) := Stop × St σ M

/-- Thread `j` makes its request. -/
def act [Inhabited M] (st : St σ M) (j : Nat) : Except (Stopped σ M) (St σ M) :=
  let tg := st.tg
  match st.ths[j]! with
  | .load l n line _ _ =>
    if n = 0 then .error (.fault tg (some j) line (.unsupported "empty access"), st) else
    match mem.load st.mem l n with
    | .error f => .error (.fault tg (some j) line f, st)
    | .ok bs => .ok ((((st.row j l n .r .empty).sev (.acc tg j line l n false false .empty .notatomic 0)).ev (some j) .load l bs .empty line).answer next j bs)
  | .store l bs line _ =>
    if bs.size = 0 then .error (.fault tg (some j) line (.unsupported "empty access"), st) else
    match st.store mem l bs with
    | .error (f, st) => .error (.fault tg (some j) line f, st)
    | .ok st => .ok ((((st.row j l bs.size .w bs).sev (.acc tg j line l bs.size true false bs .notatomic 0)).ev (some j) .store l .empty bs line).answer next j .empty)
  | .atomic l n upd ord sc line _ _ =>
    if n = 0 then .error (.fault tg (some j) line (.unsupported "empty access"), st) else
    match mem.load st.mem l n with
    | .error f => .error (.fault tg (some j) line f, st)
    | .ok old =>
      match upd old with
      | none => .ok ((((st.rowA j l n .l).sev (.acc tg j line l n false true .empty ord sc)).ev (some j) .atomic l old .empty line).answer next j old)
      | some new =>
        if new.size ≠ n then
          .error (.fault tg (some j) line (.unsupported "atomic result of another size"), st)
        else
        match st.store mem l new with
        | .error (f, st) => .error (.fault tg (some j) line f, st)
        | .ok st => .ok ((((st.rowA j l n .a).sev (.acc tg j line l n true true .empty ord sc)).ev (some j) .atomic l old new line).answer next j old)
  | .fence fl ord sc _ => .ok (({ st with syncs := st.syncs + 1 }.sev (.fence tg j ord sc fl)).answer next j .empty)
  | .fault f line _ => .error (.fault tg (some j) line f, st)
  | _ => .error (.badChoice tg (.run j), st)

def sgLanes (n g : Nat) : List Nat := (List.range' (SIMD * g) SIMD).filter (· < n)

def bestSite (ths : Array (Yield σ M)) (lanes : List Nat) : Option Nat :=
  (lanes.foldl (fun acc j => match ths[j]! with
    | .coll site prio .. => match acc with
      | some (_, p) => if prio < p then some (site, prio) else acc
      | none => some (site, prio)
    | _ => acc) none).map (·.1)

def collLanes (ths : Array (Yield σ M)) (lanes : List Nat) (site : Nat) :
    List (Nat × (Coll × Array Val)) :=
  lanes.filterMap fun j => match ths[j]! with
    | .coll s _ c args _ _ => if s = site then some (j, (c, args)) else none
    | _ => none

def fireSlot (site : Nat) (outs : Array Out) (j : Nat) (y : Yield σ M) : Yield σ M :=
  match y with | .coll s' _ _ _ s k => if s' = site then next (k s outs[j % SIMD]!) else y | _ => y

def collFlags (args : Array Val) : Nat :=
  match (args[0]? : Option Val) with | some (.int _ b) => b.toNat | _ => 3

def sgMask (cs : List (Nat × (Coll × Array Val))) : UInt32 :=
  cs.foldl (fun m (j, _) => m ||| ((1 : UInt32) <<< UInt32.ofNat (j % SIMD))) 0

/-- Sentinel collective args marking a `simdgroup_matrix_8x8_{load,store}` lane sync (not a memory barrier). -/
def matSyncArgs : Array Val := #[.poison .void]

def isMatSyncColl (c : Coll) (args : Array Val) : Bool :=
  c.kind == .sync && match args.toList with | [.poison .void] => true | _ => false

def sgBarInfo (cs : List (Nat × (Coll × Array Val))) : Nat × Bool × Bool × UInt32 :=
  let mask := sgMask cs
  match cs with
  | [] => (0, false, false, 0)
  | (_, c, args) :: rest =>
    let isRealSync (c' : Coll) (a' : Array Val) : Bool :=
      c'.kind == .sync && !c'.quad && !isMatSyncColl c' a'
    let isMemBar := isRealSync c args && rest.all fun (_, c', a') => isRealSync c' a'
    let fl := if isMemBar then rest.foldl (fun acc (_, _, a) => acc &&& collFlags a) (collFlags args) else 0
    (fl, isMemBar, c.quad, mask)

def sgQuadMasks (mask : UInt32) : List UInt32 :=
  (List.range 8).filterMap fun q =>
    let qm := mask &&& ((0xF : UInt32) <<< UInt32.ofNat (4 * q))
    if qm != 0 then some qm else none

def pushQuadSync (tr : Array SyncEv) (cap tg g : Nat) (cond : Bool) (qs : List UInt32) : Array SyncEv :=
  if !cond then tr else qs.foldl (fun a m => if a.size < cap then a.push (.sgBar tg g 0 false m) else a) tr

/-- Fire the collective SIMD group `g` waits at. -/
def fireSg (st : St σ M) (g : Nat) : Except (Stopped σ M) (St σ M) :=
  let lanes := sgLanes st.ths.size g
  match bestSite st.ths lanes with
  | none => .ok st
  | some site =>
    let part := lanes.any fun j => match st.ths[j]! with
      | .done _ => false | .coll s .. => s != site | _ => true
    let cs := collLanes st.ths lanes site
    let (fl, isMemBar, isQuad, mask) := sgBarInfo cs
    let qMasks := if isQuad then sgQuadMasks mask else []
    let (firstEv, restSync) := match isQuad, qMasks with
      | true, q0 :: qs =>
        (SyncEv.sgBar st.tg g 0 false q0, pushQuadSync st.syncTrace st.traceCap st.tg g (!part) qs)
      | true, [] => (SyncEv.sgBar st.tg g 0 false 0, st.syncTrace)
      | false, _ => (SyncEv.sgBar st.tg g fl isMemBar mask, st.syncTrace)
    match combine cs with
    | .error f => .error (.fault st.tg none site f, st)
    | .ok outs =>
      .ok ({ st with
        ths := lanes.foldl (fun a j => a.modify j (fireSlot next site outs j)) st.ths
        cur := 0
        notes := if part then st.notes.push (.partialColl st.tg g site) else st.notes
        syncTrace := restSync }.sev firstEv (!part))

def fireRound (st : St σ M) : Except (Stopped σ M) (St σ M) :=
  (List.range ((st.ths.size + SIMD - 1) / SIMD)).foldlM (fireSg next) st

def addSite (l : List (Nat × Nat)) (p s : Nat) : List (Nat × Nat) :=
  if l.any (·.2 == s) then l else l.takeWhile (·.1 ≤ p) ++ (p, s) :: l.dropWhile (·.1 ≤ p)

def Yield.barSite? {σ M : Type} : Yield σ M → Option Nat | .barrier s .. => some s | _ => none
def Yield.isBar {σ M : Type} : Yield σ M → Bool | .barrier .. => true | _ => false
def barSlot (y : Yield σ M) : Yield σ M := match y with | .barrier _ _ _ s => next s | _ => y
def Yield.barFlags? {σ M : Type} : Yield σ M → Option Nat | .barrier _ _ fl _ => some fl | _ => none

def barFlags {σ M : Type} (ths : Array (Yield σ M)) : Nat :=
  (ths.foldl (fun acc y => match y.barFlags? with
    | some fl => some (match acc with | some a => a &&& fl | none => fl)
    | none => acc) none).getD 3

/-- Fire the barrier for threads waiting at one. -/
def fireBarrier (st : St σ M) : Except (Stopped σ M) (St σ M) :=
  let js := List.range st.ths.size
  match js.find? (fun j => !(st.ths[j]!.isBar || st.ths[j]!.isDone)) with
  | some j => .error (.fault st.tg (some j) 0 (.unsupported "scheduler: a thread neither waits nor returned"), st)
  | none =>
    let t0 := (js.findSome? fun j => st.ths[j]!.barSite?).getD 0
    let fl := barFlags st.ths
    let notes := if js.all (fun j => st.ths[j]!.barSite?.all (· == t0)) then st.notes else
      let sites := js.foldl (fun acc j => match st.ths[j]! with
        | .barrier site prio _ _ => addSite acc prio site | _ => acc) []
      st.notes.push (.barrierDivergence st.tg st.epoch (sites.map (·.2)))
    let allWait := js.all (fun j => st.ths[j]!.isBar)
    let waiting := (js.filter fun j => st.ths[j]!.isBar).length
    let part : Option (Array Bool) := if allWait then none else some (st.ths.map (·.isBar))
    let notes := if allWait then notes else notes.push (.exitBeforeBarrier st.tg st.epoch (st.ths.size - waiting) waiting)
    .ok (({ st with notes, epoch := st.epoch + 1, cur := 0,
                    ths := js.foldl (fun a j => a.modify j (barSlot next)) st.ths }.sev (.bar st.tg fl part)).ev
          none .barrier default .empty .empty t0 fl)

def firstFrom (ths : Array (Yield σ M)) (j : Nat) : Option Nat :=
  if h : j < ths.size then if ths[j].runnable then some j else firstFrom ths (j + 1) else none
termination_by ths.size - j

def canFire (st : St σ M) (g : Nat) : Bool :=
  let lanes := sgLanes st.ths.size g
  lanes.any (fun j => st.ths[j]!.isColl) && lanes.all (fun j => !st.ths[j]!.runnable)

def pick [Inhabited M] (st : St σ M) (c : Choice) (rest : List Choice) : Except (Stopped σ M) (Move σ M) :=
  match c with
  | .run t => if t < st.ths.size ∧ st.ths[t]!.runnable then (act next mem st t).map (.step · rest) else .error (.badChoice st.tg c, st)
  | .fire g => if canFire st g then (fireSg next st g).map (.step · rest) else .error (.badChoice st.tg c, st)

def Yield.woken (m : M) : Yield σ M → Bool
  | .spin l v _ _ => match mem.load m l v.size with | .ok b => b.data != v.data | .error _ => false
  | _ => false

def spinSlot (y : Yield σ M) : Yield σ M := match y with | .spin _ _ _ s => next s | _ => y

def wake (st : St σ M) : Option (St σ M) :=
  let js := (List.range st.ths.size).filter fun j => st.ths[j]!.woken mem st.mem
  if js.isEmpty then none
  else some { st with ths := js.foldl (fun a j => a.modify j (spinSlot next)) st.ths, cur := 0, syncs := st.syncs + 1 }

def move [Inhabited M] (st : St σ M) (sch : List Choice) : Except (Stopped σ M) (Move σ M) :=
  match firstFrom st.ths st.cur with
  | some t => match sch with
    | c :: rest => pick next mem st c rest
    | [] => (act next mem { st with cur := t } t).map (.step · [])
  | none =>
    match wake next mem st with
    | some st => .ok (.step st sch)
    | none =>
    if st.ths.any (·.isColl) then match sch with
      | c :: rest => pick next mem st c rest
      | [] => (fireRound next st).map (.step · [])
    else if st.ths.any (·.isSpin) then .ok (.stop st false)
    else if st.ths.all (·.isDone) then .ok (.stop st true)
    else (fireBarrier next st).map (.step · sch)

def loop [Inhabited M] : Nat → St σ M → List Choice → Except (Stopped σ M) (St σ M × Bool)
  | 0, st, _ => .error (.fault st.tg none 0 .budget, st)
  | fuel + 1, st, sch => match move next mem st sch with
    | .error e => .error e
    | .ok (.stop st b) => .ok (st, b)
    | .ok (.step st sch) => loop fuel st sch

def start (init : Nat → σ) (n tg : Nat) (m : M) (log : Array Row := #[])
    (notes : Array Note := #[]) (syncs : Nat := 0) : St σ M :=
  { ths := (Array.range n).map (fun j => next (init j)), mem := m, tg, epoch := 0, log, notes, syncs, cur := 0 }

structure GridRes (M α : Type) where
  mem : M
  log : Array Row
  notes : Array Note
  syncs : Nat
  done : Array Nat
  stop : Option Stop
  out : α

def runGrid [Inhabited M] {α : Type} (init : Nat → Nat → σ) (fresh : Nat → M → M) (sched : Nat → List Choice)
    (fuel : Nat) (keep : α → Nat → Array (Yield σ M) → α) (out0 : α) (tgs : List (Nat × Nat)) (m : M) : GridRes M α :=
  go tgs { mem := m, log := #[], notes := #[], syncs := 0, done := #[], stop := none, out := out0 }
where
  go : List (Nat × Nat) → GridRes M α → GridRes M α
    | [], r => r
    | (tg, n) :: rest, r =>
      match loop next mem fuel (start next (init tg) n tg (fresh tg r.mem) r.log r.notes r.syncs) (sched tg) with
      | .error (e, _) => { r with stop := some e }
      | .ok (_, false) => { r with stop := some (.fault tg none 0 (.unsupported "a spin-wait on another threadgroup")) }
      | .ok (st, true) =>
        go rest { mem := st.mem, log := st.log, notes := st.notes, syncs := st.syncs,
                  done := r.done.push tg, stop := none, out := keep r.out tg st.ths }

end Sched

end AIRLean.Sem.Group
