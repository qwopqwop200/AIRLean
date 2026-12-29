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
monitor (`Sem.Monitor`) on every step, matching `tests/sem_ref/machine.py`. Any condition the
finder does not decide identically to the interpreter stops with `Fault.unsupported` for fallback.
-/

namespace AIRLean.Sem.Finder
open AIRLean.IR AIRLean.Sem AIRLean.Sem.Eval AIRLean.Sem.Shadow AIRLean.Sem.Rules
open AIRLean.Sem.Monitor AIRLean.Sem.Group
open AIRLean.Sem.CollSh (comb)

abbrev Th := GroupEval.Th Concrete.Priv

/-- A shared allocation: size, address space, and view base offset (`Alloc.abase`). -/
structure AInfo where
  size : Nat
  space : Nat
  abase : Nat := 0
  deriving Inhabited

/-- Origin of a poison-like value read from memory (`Bad.loc`, `Bad.addr`). -/
structure Origin where
  alloc : Nat
  off : Int
  bytes : Nat
  allocaLine : Option Nat := none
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
  definite : Bool := true
  tg : Dim3
  lid : Dim3
  other : Option (Dim3 × Dim3) := none
  rule : String
  alloc : Option Nat := none
  offset : Int := 0
  bytes : Nat := 0
  useWhat : String := ""
  useAlloc : Option Nat := none
  originLine : Nat := 0
  originZero : Bool := false
  ovf : Option Nat := none
  afterReturn : Bool := false
  origin : Option Origin := none
  allocaLine : Option Nat := none
  allocaSize : Nat := 0
  useLine : Nat := 0
  lines : List Nat := []
  sizes : List Nat := []
  count : Nat := 1
  gepLine : Nat := 0
  lowLine : Nat := 0
  approx : Bool := false
  align : Nat := 0
  elemAligned : Nat := 0
  note : String := ""
  mw : Option UInt8 := none
  race : Option RaceDet.Info := none
  raceUse : Option (Nat × String × Nat) := none
  raw : Option (Bool × Bool) := none
  texture : Option (Nat × Array Nat × Nat × Nat) := none
  deriving Inhabited

/-- A root a kernel write may be based on (`loops._written`). -/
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
  inInit : Bool := false
  shared : Std.HashMap Nat AInfo
  zero : Ty → R Val
  annotated : Std.HashSet Nat := {}
  ctlSync : Array (Array Bool) := #[]
  gpu : Int → Option Ptr := fun _ => none
  view : Nat → Option (Nat × Nat) := fun _ => none
  fcDefined : Std.HashMap Nat Bool := {}
  rtHandles : Std.HashSet Nat := {}
  ptrLines : Std.HashSet Nat := {}
  written : Option (Array WRoot) := none
  volatile : Std.HashSet Nat := {}
  tex : Array Check.Texture.Tex := #[]
  dx : Option DiffExec.Opts := none
  unbound : Std.HashMap Nat Nat := {}
  nax : Bool := false
  naxCoopVerified : Bool := false
  naxConvVerified : Bool := false
  kfn : Nat := 0

/-- A raw GPU address (`Machine.is_raw_gpu_address`): id 0 in `[2^32, 2^48)`. -/
def isRaw (q : Ptr) : Bool := q.alloc == 0 && (2 ^ 32 : Int) ≤ q.off && q.off < 2 ^ 48

/-- `q` resolved to its backing holder allocation when it is a view (`Cfg.view`). -/
def Cfg.viewOf (c : Cfg) (q : Ptr) : Ptr :=
  match c.view q.alloc with | some (h, at_) => ⟨h, at_ + q.off⟩ | none => q

/-- Canonical backing pointer of `v` (raw address translated, view resolved), for NaN marks. -/
def Cfg.home (c : Cfg) (v : Val) : Val :=
  match v with
  | .ptr as q =>
    if isRaw q then match c.gpu q.off with | some q' => .ptr as (c.viewOf q') | none => v
    else .ptr as (c.viewOf q)
  | _ => v

/-- An atomic waiting for the scheduler's answer (`Machine.atomic_access`). -/
structure PendAt where
  alloc : Nat
  off : Nat
  n : Nat
  space : Nat
  osh : Sh
  ns : Sh
  fnds : Array Fnd := #[]
  storeOnly : Bool := false
  dst : Nat := 0
  fk : Option FKind := none
  back : Option (Nat × Nat) := none
  taint : Bool := false
  cmpTaint : Bool := false
  got : Option (Option ByteArray) := none
  sem : RaceDet.Sem := RaceDet.relaxed
  deriving Inhabited

/-- Atomic writers of a location (`Machine.awr`). -/
structure Awr where
  lins : Array Nat := #[]
  epoch : Nat
  tids : Array Nat := #[]
  last : Option Nat := none

inductive AKind where | load | store | rmw deriving BEq

/-- `Machine._schedule_dependent`: whether atomic `k` may observe another value under another schedule. -/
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

/-- Brent's cycle detection over block entries past the step budget (`loops.prove_cycle`). -/
structure Proof where
  line : Nat
  steps0 : Nat
  wkeys : Std.HashSet Nat
  power : Nat := 1
  lam : Nat := 1
  snapPc : Nat
  snap : Array Val
  loaded : Std.HashSet Nat := {}
  stored : Std.HashSet Nat := {}
  lines : Std.HashSet Nat
  steps : Nat := 0
  entries : Nat := 0
  entry : Nat
  chk : Nat := 0
  result : Option (Option (Nat × Nat × Array Nat)) := none
  gated : Bool := false
  deriving Inhabited

def maxEntries : Nat := 2 ^ 16

/-- A finder thread: evaluator thread, register shadows, and per-thread monitor state. -/
structure FT where
  g : Th
  sh : TSh
  lazy : Bool := true
  lastAdd : Option (Loc × Nat) := none
  barTaint : Bool := false
  via : Option (Nat × Nat × Nat) := none
  seen : Std.HashSet Nat := {}
  partRead : Bool := false
  partLines : Std.HashSet Nat := {}
  allocas : Std.HashMap Nat Nat := {}
  collIn : Array Shd := #[]
  pendAt : Option PendAt := none
  rtaint : Bool := false
  plain : Bool := false
  fence : Option RaceDet.Sem := none
  proof : Option Proof := none
  nanLd : Option Ty := none
  tens : Bool := false
  seg : Nat := 0
  quiet : Bool := false
  ivs : Std.HashMap Nat SpecUlp.Interval := {}

instance : Inhabited FT := ⟨{ g := default, sh := default }⟩

/-- What a thread's run collects (findings, may-write tracking, NaN/atomic/texture/probe/trace state). -/
structure Acc where
  fs : Array Fnd := #[]
  mw : Nat := 0
  nan : Std.HashSet Nat := {}
  rt : Bool := false
  lvl : UInt8 := 0
  stamped : Nat := 0
  awr : Std.HashMap (Nat × Nat × Nat) Awr := {}
  lin : Nat := 0
  epoch : Nat := 0
  epDev : Nat := 0
  epTg : Nat := 0
  syncTaint : Bool := false
  ovf : Array String := #[]
  frees : Nat := 0
  emu64 : Std.HashMap (Nat × Nat) (Array (Dim3 × Dim3)) := {}
  oobw : Bool := false
  tex : Texture.Dyn := {}
  dx : DiffExec.Probe := {}
  tr : Option WitTrace := none

/-- Stamp findings so far with `lvl`, then raise `lvl` to `max a.lvl l`. -/
def Acc.stamp (a : Acc) (l : UInt8) : Acc :=
  let fs := if a.stamped == a.fs.size then a.fs
    else (List.range' a.stamped (a.fs.size - a.stamped)).foldl
      (fun fs i => fs.modify i fun f => { f with mw := some a.lvl }) a.fs
  { a with fs, stamped := fs.size, lvl := max a.lvl l }

/-- Does a load of `n` bytes at `off` of `id` read a tainted byte (`Machine.read_tainted`)? -/
def readsTainted (ms : MemShs) (id : Nat) (off : Int) (n : Nat) : Bool :=
  match ms.get? id with
  | some (cell, _) => let o := off.toNat; off ≥ 0 && cell.readsTainted o n
  | none => true

/-- A use of uninitialised threadgroup memory, reported at threadgroup end (`Run.tgUninit`). -/
def lateUninit (w : WitTrace) (f : Fnd) : Bool :=
  f.kind == "uninit-read" && f.origin.any fun o => o.allocaLine.isNone && w.late.contains o.alloc

structure Res where
  y : Yield FT Mem
  ms : MemShs
  acc : Acc
  ft : FT

instance : Inhabited Res := ⟨⟨.done default, {}, {}, default⟩⟩

def cont (ft : FT) (th : Th) : FT := { ft with g := th, lazy := true }

@[inline] def cont' (ft : FT) (k : Th → Th) : FT := let g := ft.g; cont { ft with g := default } (k g)

def lift (ft : FT) : Yield Th Mem → Yield FT Mem
  | .load l n line s k => .load l n line (cont ft s) fun ft bs => cont' ft fun g => k g bs
  | .store l b line s => .store l b line (cont ft s)
  | .atomic l n u o sc line s k => .atomic l n u o sc line (cont ft s) fun ft bs =>
    let ft := cont' ft fun g => k g bs
    match ft.pendAt with | some p => { ft with pendAt := some { p with got := some (u bs) } } | none => ft
  | .fence fl o sc s => .fence fl o sc (cont ft s)
  | .coll site prio co args s k => .coll site prio co args (cont ft s) fun ft o => cont' ft fun g => k g o
  | .barrier site prio fl s => .barrier site prio fl (cont ft s)
  | .spin l v line s => .spin l v line (cont ft s)
  | .done s => .done (cont ft s)
  | .fault f line s => .fault f line (cont ft s)

def lazyNext (ft : FT) : Yield FT Mem :=
  if ft.lazy then .fence 0 .monotonic 0 { ft with lazy := false, seg := ft.g.t.steps }
  else .fault (.unsupported "finder: a thread ran outside its turn") 0 ft

/-- `2^39` (`state.WILD`). Not inlined to avoid rebuilding a bignum literal at every use. -/
@[noinline] def wildOff : Nat := 2 ^ 39

def stop {α : Type} (why : String) : Except String α := .error why
def dataOnly : String := " (data only: wraps on hardware)"

def badRule : Kind → String
  | .uninit => "uninit-use" | .inactive => "inactive-lane-use" | .stale => "stale-tensor-use"
  | _ => "poison-use"

def useStr (k : Kind) : Use → String
  | .address => "memory address" | .divisor => "divisor" | .store => "value stored"
  | .branch _ => if k.garbage then "branch condition controlling device-memory writes" else "branch condition"

def originOf (ft : FT) (b : Bad) : Option Origin := do
  let (a, off, n) ← b.loc
  if a < 2 ^ 23 then return { alloc := a, off, bytes := n }
  let l ← ft.allocas.get? a
  let pm := ft.g.pm
  return { alloc := a, off, bytes := n, allocaLine := some l,
           allocaSize := ((pm.mem.get? (a - pm.base + firstId)).map (·.size)).getD 0 }

/-- Convert a monitor finding to an interpreter `Fnd` (`.error`: fall back). -/
def conv (ann : Std.HashSet Nat) (ft : FT) (useLine : Nat) (useAlloc : Option Nat)
    (gep : Option Nat) (acc : Option (Ptr × Nat)) (f : Monitor.Finding) : Except String Fnd :=
  let ctx := ft.g.t.ctx
  let base : Fnd := { kind := f.kind, line := f.line, tg := ctx.tg, lid := ctx.lid, rule := "", definite := f.tier == .definite }
  match f.basis with
  | .use p s u => match s.bad with
    | some b =>
      if b.kind == .race then
        let definite := !p.high && !b.taint
        let ua := if u == .store then useAlloc else none
        match b.loc with
        | some (i, _, _) => .ok { base with kind := "race", line := b.line, definite, useAlloc := ua, raceUse := some (i, useStr b.kind u, useLine) }
        | none => stop "a race value without its race"
      else
      let ua := if u == .store then useAlloc else none
      let what := useStr b.kind u ++ (if b.kind == .overflow && u == .store then dataOnly else "")
      let f := { base with rule := badRule b.kind, useWhat := what, useAlloc := ua, originLine := b.line, originZero := b.zero, useLine,
                           ovf := if b.kind == .overflow then b.loc.map (·.1) else none }
      if b.kind == .uninit || b.kind == .stale then
        if ft.partLines.contains b.line then stop s!"a value read from partly initialised bytes at line {b.line}"
        else match originOf ft b with
        | some o => .ok { f with origin := some o, kind := if b.kind == .stale && ann.contains o.alloc then "oob-annotated" else f.kind }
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

def accessFnd (ctx : ThreadCtx) (kind : String) (line : Nat) (pa : Path) (a : Sh) (q : Ptr) (n : Nat) : Except String Fnd :=
  let f := Finding.access kind line pa a
  .ok { kind, line, tg := ctx.tg, lid := ctx.lid, rule := "out-of-bounds",
        alloc := some q.alloc, offset := q.off, bytes := n, definite := f.tier == .definite,
        approx := a.bad.isNone && a.lvl == .apx,
        gepLine := match a.bad with | some b => if b.kind == .gepOob then b.line else 0 | none => 0 }

def constWriteFnd (ctx : ThreadCtx) (line : Nat) (pa : Path) (a : Sh) (q : Ptr) (n : Nat) : Except String Fnd :=
  (accessFnd ctx "oob-write" line pa a q n).map fun f => { f with rule := "constant-write" }

def memcpyOverlapFnd (ctx : ThreadCtx) (line : Nat) (pa : Path) (sd ss sn : Sh) : Fnd :=
  let j := (sd.join ss).join sn
  { kind := "memcpy-overlap", line, tg := ctx.tg, lid := ctx.lid, rule := "poison-use",
    definite := !pa.high && j.isExact && j.bad.isNone, useWhat := "overlapping llvm.memcpy", useLine := line, originLine := line }

def isOverlappingMemcpy (c : Cfg) (name : String) (args : Array Val) : Bool :=
  if !name.startsWith "llvm.memcpy" then false
  else match args[0]?.map c.home, args[1]?.map c.home, GroupEval.natArg args[2]? with
    | some (.ptr _ qd), some (.ptr _ qs), some n => Concrete.rangesOverlap qd.alloc qd.off qs.alloc qs.off n
    | _, _, _ => false

def wild : Int := -2 ^ 63

def addrUid (p : Ptr) : Int :=
  if p.alloc == 0 then p.off / 2 ^ 40 else p.alloc + (2 ^ 39 + p.off) / 2 ^ 40

def gepFar (b q : Ptr) : Bool :=
  let (ub, uq) := (addrUid b, addrUid q)
  ub != uq && !(0 ≤ ub && ub < firstId && 0 ≤ uq && uq < firstId)

@[inline] def taintOne (x : Sh) : Sh := { lvl := .gen, bad := x.bad.map ({ · with taint := true }) }
def taintSh (s : Shd) : Shd := s.map taintOne

@[inline] def ptrSh (x : Sh) : Sh := match x.bad with
  | some b => { x with bad := some { b with taint := true } }
  | none => { x with lvl := x.lvl.join .gen }

@[inline] def racySh (b : Bad) (x : Sh) : Sh := { x with bad := some b }

def nullFnd? (ctx : ThreadCtx) (kind : String) (line : Nat) (pa : Path) (a : Sh) (q : Ptr) (n : Nat) : Option Fnd :=
  let wildPtr := wild ≤ q.off && q.off < wild + 2 ^ 39
  if q.alloc == 0 && ((0 ≤ q.off && q.off < 2 ^ 39 && a.isExact) || wildPtr) &&
      a.bad.all (·.kind == .gepOob) then
    some { kind, line, tg := ctx.tg, lid := ctx.lid, rule := "null-access", alloc := some 0,
           offset := if wildPtr then q.off - wild else q.off, bytes := n,
           definite := (Finding.access kind line pa a).tier == .definite,
           gepLine := match a.bad with | some b => if b.kind == .gepOob then b.line else 0 | none => 0 }
  else none

def rootsAt (c : Cfg) (fn : Nat) (o : Option Opnd) : Option (Array Root) :=
  match o, (c.mp.fns[fn]?).getD none with | some o, some mf => opndRoots mf o | _, _ => none

def mayBeUnbound (c : Cfg) (fn : Nat) (rs : Option (Array Root)) : Bool :=
  !c.unbound.isEmpty && match rs with
  | some rs => rs.any fun | .param i => fn != c.kfn || c.unbound.contains i | .global _ => false
  | none => true

def unboundFnd (c : Cfg) (fn : Nat) (o : Option Opnd) (x : Fnd) : Fnd :=
  let rs := rootsAt c fn o
  if !mayBeUnbound c fn rs then x else
  let one := match rs with | some #[.param i] => if fn == c.kfn then c.unbound.get? i else none | _ => none
  match one with
  | some id => { x with rule := "out-of-bounds", alloc := some id, offset := if x.offset < 0 then x.offset + 2 ^ 39 else x.offset, definite := false }
  | none => { x with definite := false }

theorem unboundFnd_definite {c : Cfg} {fn : Nat} {o : Option Opnd} {x : Fnd}
    (h : (unboundFnd c fn o x).definite = true) :
    x.definite = true ∧ mayBeUnbound c fn (rootsAt c fn o) = false := by
  unfold unboundFnd at h; dsimp only at h; split at h
  · simp_all
  · split at h <;> simp at h

def gepOf (a : Sh) : Option Nat := match a.bad with | some b => if b.kind == .gepOob then some b.line else none | none => none

def convAll (ann : Std.HashSet Nat) (ft : FT) (line : Nat) (fs : Array Monitor.Finding)
    (useAlloc : Option Nat := none) (gep : Option Nat := none) (acc : Option (Ptr × Nat) := none) :
    Except String (Array Fnd) :=
  fs.mapM (conv ann ft line useAlloc gep acc)

def texFnd (ann : Std.HashSet Nat) (ft : FT) (line : Nat) : Texture.TF → Except String Fnd
  | .bad s use u note => do
    let some f := Monitor.Finding.use? line ft.sh.path s u | stop s!"a texture use at line {line}"
    let x ← conv ann ft line none none none f
    let use := if u == .store && s.bad.any (·.kind == .overflow) then use ++ " (data only: wraps on hardware)" else use
    let x := { x with note, definite := x.definite && note.isEmpty }
    pure (match x.raceUse with | some (i, _, ul) => { x with raceUse := some (i, use, ul) } | none => { x with useWhat := use, useAlloc := none })
  | .oob w k coord lod sl =>
    let ctx := ft.g.t.ctx
    pure { kind := if w then "oob-write" else "oob-read", line, tg := ctx.tg, lid := ctx.lid, rule := "", definite := false, texture := some (k, coord, lod, sl) }
  | .race w ow k coord lod sl otg olid oline exact =>
    let ctx := ft.g.t.ctx
    pure { kind := "race", line, tg := ctx.tg, lid := ctx.lid, other := some (otg, olid), rule := "race-texture",
           definite := exact, texture := some (k, coord, lod, sl), sizes := [if w then 1 else 0, if ow then 1 else 0, oline] }

def maxLeaf : LTree → Nat
  | .leaf _ n _ | .run _ _ _ n _ => n
  | .node xs => xs.attach.foldl (fun m ⟨x, _⟩ => max m (maxLeaf x)) 0

def misFnd (L : Layout) (ctx : ThreadCtx) (line : Nat) (pa : Path) (a : Sh) (ty : Ty) (id : Nat)
    (off : Int) (n abase al : Nat) : Fnd :=
  let elem := ((ltree L 64 ty 0).map maxLeaf).getD n
  let o := off + abase
  let elemOk := elem < al && o % elem == 0
  { kind := "misaligned", line, tg := ctx.tg, lid := ctx.lid, rule := "misaligned",
    alloc := some id, offset := off, bytes := n, align := al, elemAligned := if elemOk then elem else 0,
    definite := !pa.high && a.isExact && a.bad.isNone && !elemOk }

def noteOrigin (ft : FT) (line : Nat) (s : Shd) (load : Bool := true) : FT :=
  let one (ft : FT) (x : Sh) (scalar : Bool) : FT := match x.bad with
    | some b =>
      if b.line != line || !(b.kind == .uninit || b.kind == .stale) then ft
      else { ft with seen := ft.seen.insert line, partRead := ft.partRead || (scalar && b.part.isSome) }
    | none => ft
  match s with
  | .one x => one ft x load
  | .many xs => xs.foldl (fun ft x => one ft x.summary false) ft

def partOp : POp → Option (Opnd × UInt64 × UInt64 × UInt64 × UInt64)
  | .cast .trunc [] _ (.int w) a _ => if w ≤ 64 then some (a, mask w, 0, 0, 0) else none
  | .ibin o [] (.int w) a (.const (.int _ k)) =>
    if w ≤ 64 then
      let m := mask w; let k := k &&& m
      match o with
      | .and => some (a, k, 0, 0, 0)
      | .lshr | .ashr =>
        if k.toNat ≥ w then none
        else some (a, m &&& ~~~((1 <<< k) - 1), k,
          if o == .ashr && w - k.toNat < 64 then m &&& ~~~((1 <<< (w - k.toNat).toUInt64) - 1) else 0, (w - 1).toUInt64)
      | _ => none
    else none
  | _ => none
where
  mask (w : Nat) : UInt64 := if w ≥ 64 then 0xFFFFFFFFFFFFFFFF else (1 <<< w.toUInt64) - 1

def exactPartFuel (code : Array PI) : Nat → Opnd → Bool
  | 0, _ | _, .const _ => false
  | fuel + 1, .reg r => match (code.find? (·.dst == r)).map PI.op with
    | some (POp.load (.int w) _ _) => w ≤ 64
    | some (POp.cast .zext [] _ (.int w) a _) => w ≤ 64 && exactPartFuel code fuel a
    | some op => match partOp op with | some (a, _) => exactPartFuel code fuel a | none => false
    | none => false

def exactPart (code : Array PI) (o : Opnd) : Bool := exactPartFuel code (code.size + 1) o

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

def narrow (code : Array PI) (ft : FT) (ins : PI) : FT :=
  let regs := ft.sh.regs
  let set (s : Sh) : FT := { ft with sh := { ft.sh with regs := regs.setIfInBounds ins.dst (writeSh ft.sh.path (.one s)) } }
  let part? (a : Opnd) : Option (Sh × Bad) := match shOf regs a with
    | .one x => match x.bad with | some b => if b.part.isSome then some (x, b) else none | none => none
    | _ => none
  match ins.op with
  | .cast .zext _ _ (.int w) a _ => if w ≤ 64 then match part? a with | some (x, _) => set x | none => ft else ft
  | .cast .bitcast _ _ (.vec n e) a _ => match part? a with
    | some (x, b) =>
      if !exactPart code a then ft else
      match e with
      | .int eb =>
        if eb == 0 || n * eb > 64 then { ft with partLines := ft.partLines.insert b.line }
        else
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

def hasNaN : Val → Bool
  | .flt k b => AIRLean.Sem.Float.isNaN k b
  | .vec es | .agg es => es.attach.any fun ⟨e, _⟩ => hasNaN e
  | _ => false

def exactSh (s : Shd) : Bool := s.clean

def nonFloat (L : Layout) : Nat → Ty → Bool
  | 0, _ => true
  | f + 1, t => match L.resolve t with
    | .float _ => false | .vec _ e | .arr _ e => nonFloat L f e | .struct es _ => es.any (nonFloat L f) | _ => true

def nanLoad (L : Layout) (fs : Acc) (ty : Ty) (v : Val) : Bool :=
  match v with | .ptr _ q => fs.nan.contains q.alloc && nonFloat L 64 ty | _ => false

/-- Offsets and sizes of the non-float leaves of `ty` at `o`. -/
def intLeaves (L : Layout) : Nat → Ty → Nat → Option (Array (Nat × Nat))
  | 0, _, _ => none
  | f + 1, t, o =>
    let strideLeaves (t' e : Ty) (n : Nat) := do
      let s ← (L.stride t').toOption
      (List.range n).foldlM (fun acc i => return acc ++ (← intLeaves L f e (o + i * s))) #[]
    match L.resolve t with
    | .float _ => some #[]
    | .int w => some #[(o, (w + 7) / 8)]
    | .ptr .. => some #[(o, 8)]
    | t@(.vec n e) => match L.resolve e with
      | .int 1 => if n == 0 then some #[] else some #[(o, (n + 7) / 8)]
      | _ => strideLeaves t e n
    | t@(.arr n e) => strideLeaves t e n
    | .struct fs packed => do
      let offs ← (L.fieldOffsets fs packed).toOption
      (fs.zip offs).foldlM (fun acc (ft, fo) => return acc ++ (← intLeaves L f ft (o + fo))) #[]
    | _ => none

def nanPats : Array (List UInt8) :=
  #[[0, 0, 0xc0, 0x7f], [0, 0, 0xc0, 0xff], [0, 0x7e], [0, 0xfe], [0xc0, 0x7f], [0xc0, 0xff]]

/-- Whether a non-float leaf of `ty` at `off` overlaps canonical NaN bytes (`machine._reads_nan_bits`). -/
def nanBits (L : Layout) (ty : Ty) (off : Nat) (get : Nat → Option UInt8) : Option Bool := do
  let ls ← intLeaves L 64 ty off
  return ls.any fun (s, n) =>
    let (e, w0) := (s + n, s - 3)
    let w := ((List.range (e + 3 - w0)).foldl (fun (w, ok) i =>
      if !ok then (w, ok) else match get (w0 + i) with | some b => (w.push b, true) | none => (w, false))
      ((#[] : Array UInt8), true)).1
    nanPats.any fun pat =>
      (List.range (w.size + 1 - pat.length)).any fun i =>
        i + pat.length ≤ w.size && w0 + i < e && w0 + i + pat.length > s &&
          (pat.zipIdx.all fun (b, k) => w[i + k]! == b)

def nanStore (fs : Acc) (v ptr : Val) : Acc :=
  match ptr with | .ptr _ q => if hasNaN v then { fs with nan := fs.nan.insert q.alloc } else fs | _ => fs

@[inline] def isMemCopy (name : String) : Bool :=
  name.startsWith "llvm.memcpy" || name.startsWith "llvm.memmove"

@[inline] def saOf (regs : Array Shd) (opnds : Array Opnd) (i : Nat) : Sh :=
  (shOf regs (opnds.getD i (.const unset))).summary

@[inline] def extOpnds (ins : PI) : Array Opnd :=
  match ins.op with | .ext _ _ as => as | _ => #[]

@[inline] def isIndirectCall (op : POp) : Bool :=
  match op with | .ext name _ _ => name == "airlean.indirect_call" | _ => false

def nanCopy (fs : Acc) (ins : PI) (args : Array Val) : Acc :=
  match ins.op, args[0]?, args[1]? with
  | .ext name .., some (Val.ptr _ d), some (Val.ptr _ s) =>
    if isMemCopy name && fs.nan.contains s.alloc then { fs with nan := fs.nan.insert d.alloc } else fs
  | _, _, _ => fs

/-- Complete a pending atomic once answered by the scheduler (`Machine.atomic_access`). -/
def atomicDone (ft : FT) (p : PendAt) (wrote : Option ByteArray) (ms : MemShs) (fs : Acc) :
    FT × MemShs × Acc :=
  let k : AKind := if p.storeOnly then .store else if wrote.isSome then .rmw else .load
  let ep := if p.space == 3 then fs.epTg else fs.epDev
  let (awr, dep) := schedDep fs.awr (if p.space == 3 then fs.lin else 0, p.alloc, p.off) fs.lin ep ft.g.t.ctx.tidx k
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
    | some (a, o), none => ms.modify a fun (cell, sp) => (cell.store o p.n (if ft.sh.path.high then r.raise else r), sp)
    | _, _ => ms
  let regs := if p.dst == 0 then ft.sh.regs else ft.sh.regs.setIfInBounds p.dst (writeSh ft.sh.path (.one r))
  ({ ft with pendAt := none, sh := { ft.sh with regs } }, ms, fs)

def taintedSh : Shd := .one { lvl := .gen }

def llvmOrd : IR.Ordering → Nat
  | .unordered | .monotonic => 0 | .acquire => 2 | .release => 3 | .acq_rel | .notatomic => 4 | .seq_cst => 5

def airSem (as : Array Opnd) (io isc ifl : Nat) : RaceDet.Sem :=
  let cint (i : Nat) := match as[i]? with | some (.const (.int _ b)) => some b.toNat | _ => none
  match cint io, cint isc, cint ifl with | some o, some sc, some fl => (o, sc, fl, false) | _, _, _ => (4, 1, 0, true)

def fenceSem : POp → RaceDet.Sem
  | .fence o => (llvmOrd o, 3, 3, true) | .sync _ _ as _ => airSem as 1 2 0 | _ => (4, 1, 0, true)

section
variable (c : Cfg)

def insFn (t : Thread) : PFn := c.prog.fns.getD t.fn default
def insAt (t : Thread) : PI := (c.prog.fns.getD t.fn default).code.getD t.pc default

def ctlSyncAt (t : Thread) : Bool :=
  match c.mp.fns[t.fn]? with
  | some (some mf) => ((c.ctlSync[t.fn]?).bind (·[mf.blockOf.getD t.pc 0]?)).getD false
  | _ => false

def texBranch (ft : FT) (ins : PI) (mw : Nat) (ms : MemShs) (fs : Acc) : Except String (MemShs × Acc) :=
  if mw != 2 || c.tex.isEmpty then .ok (ms, fs) else
  match c.mp.fns[ft.g.t.fn]? with
  | some (some mf) => do
    let (dyn, ms) ← Texture.atBranch c.env c.ops c.prog c.tex mf ft.g.t ft.g.pm ft.sh ins fs.tex ms
    pure (ms, { fs with tex := dyn })
  | _ => .error "a tainted branch in a function the monitor does not know"

def skip (ft : FT) (ins : PI) (v : Option Val) (s : Shd) : FT :=
  let t := ft.g.t
  let regs := match v with | some x => t.regs.setIfInBounds ins.dst x | none => t.regs
  let shs := if ins.dst == 0 then ft.sh.regs else ft.sh.regs.setIfInBounds ins.dst (writeSh ft.sh.path s)
  { ft with g := { ft.g with t := { t with pc := t.pc + 1, regs } }, sh := { ft.sh with regs := shs } }

def sharedAcc (q : Ptr) (n : Nat) : Option AInfo :=
  match c.shared.get? q.alloc with
  | some i => if 0 ≤ q.off ∧ q.off + n ≤ i.size then some i else none
  | none => none

def rawAcc (ctx : ThreadCtx) (write : Bool) (line : Nat) (pa : Path) (a : Sh) (q : Ptr) (n : Nat) : Option (Sum Fnd Ptr) :=
  if !isRaw q then none else
  match c.gpu q.off with
  | some q' => some (.inr q')
  | none =>
    let kind := if c.env.nonres q.off then "non-resident" else "unresolved-pointer"
    some (.inl { kind, line, tg := ctx.tg, lid := ctx.lid, rule := "", definite := false,
                 offset := q.off, bytes := n, raw := some (write, !pa.high && a.isExact && a.bad.isNone) })

def setDst (ft : FT) (s : Shd) : FT :=
  let d := ft.g.t.pending
  if d == 0 then ft else { ft with sh := { ft.sh with regs := ft.sh.regs.setIfInBounds d (writeSh ft.sh.path s) } }

def answer (ft : FT) (v : Option Val) : FT := { ft with g := { ft.g with t := resume ft.g.t v } }

/-- Byte shadows after `llvm.memcpy/memmove/memset`, `air.frexp`, or `air.sincos` (`Monitor.callWrites`). -/
def memWrites (ft : FT) (ins : PI) (args : Array Val) (ms : MemShs) (apply : Bool) : Except String MemShs := do
  let .ext name _ opnds := ins.op | return ms
  let (mem, set, frexp, sc) := (isMemCopy name, name.startsWith "llvm.memset", isFrexp name, isSincos name)
  if !(mem || set || frexp || sc) then return ms
  if args.any fun | .ptr _ q => (c.view q.alloc).isSome | _ => false then
    throw s!"{name} on a view of an MTLBuffer at line {ins.line}"
  let sa := saOf ft.sh.regs opnds
  let exact (i : Nat) := (sa i).isExact && (sa i).bad.isNone
  let addrs := if frexp || sc then [1] else if mem then [0, 1, 2] else [0, 2]
  if !(mem && !apply) && !(set && (sa 0).bad.isNone && (sa 2).bad.isNone) &&
      (ft.sh.path.high || !addrs.all exact) then throw s!"{name} on non-exact data at line {ins.line}"
  if (frexp || sc) && (sa 0).bad.isSome then throw s!"{name} of a poison-like value at line {ins.line}"
  let range : Option Val → Option (Nat × Nat)
    | some (.ptr _ q) => if q.off ≥ 0 then some (q.alloc, q.off.toNat) else none | _ => none
  let (dst, n) ← if frexp || sc then
      let a0 := args.getD 0 default
      let ok0 := match (args[0]? : Option Val) with
        | some (.flt ..) => true
        | some (.vec xs) => frexp || (xs[0]? matches some (Val.flt ..))
        | _ => false
      if !ok0 then throw s!"{name}: operands at line {ins.line}"
      pure (range args[1]?, if frexp then frexpStoreBytes a0 else sincosStoreBytes a0)
    else pure (range args[0]?, (GroupEval.natArg args[2]?).getD 0)
  if mem then
    match range args[1]? with
    | some (a, o) => match ms.get? a with
      | some (cell, _) => if !(o + n ≤ cell.size) then throw s!"{name} out of bounds at line {ins.line}"
      | none => throw s!"{name} from unknown memory at line {ins.line}"
    | none => throw s!"{name} source at line {ins.line}"
  match dst with
  | some (a, o) => match ms.get? a with
    | some (cell, sp) =>
      if !(o + n ≤ cell.size) then throw s!"{name} out of bounds at line {ins.line}"
      if set && (sa 1).bad.isSome && (sp == 1 || sp == 2) then
        throw s!"{name} of a poison-like value to device memory at line {ins.line}"
      if !apply then return ms
      match (c.mp.fns[ft.g.t.fn]?).getD none with
      | some mf => return (callWrites c.env mf ft.g.t.regs ft.sh.regs ft.sh.path name opnds ms).1
      | none => throw s!"{name} in a function without a CFG at line {ins.line}"
    | none => throw s!"{name} to unknown memory at line {ins.line}"
  | none => throw s!"{name} destination at line {ins.line}"

def valEq : Val → Val → Bool
  | .int _ a, .int _ b | .flt _ a, .flt _ b => a == b
  | .wide _ l1 h1, .wide _ l2 h2 => l1 == l2 && h1 == h2
  | .ptr _ p, .ptr _ q => p == q
  | .poison _, .poison _ | .undef _, .undef _ => true
  | .vec xs, .vec ys | .agg xs, .agg ys =>
    if h : xs.size = ys.size then
      xs.attach.zipIdx.all fun (⟨x, _⟩, i) => if hi : i < ys.size then valEq x ys[i] else false
    else false
  | _, _ => false

def impure : List String :=
  ["barrier", "fence", "simd", "quad", "atomic", "wg.", "texture", "sample", "read", "write",
   "get_", "tensor", "matrix", "printf", "trap", "imageblock", "intersect"]

def proofKey (v : Val) : Except String (Nat × Nat) := match v with
  | .ptr _ q =>
    if q.alloc == 0 then .error "an access of a null or raw address in the proof"
    else .ok (q.alloc, ((c.shared.get? q.alloc).map (·.space)).getD 0)
  | _ => .error "a non-pointer address in the proof"

def proofPre (t : Thread) (sh : Array Shd) (ins : PI) (p : Proof) : Except String (Option Proof) := do
  match ins.op with
  | .atomicrmw .. | .cmpxchg .. | .fence _ | .alloca .. | .sync .. | .call .. | .ret _ => return none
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
    let pure := (name.startsWith "air." || name.startsWith "llvm.") && !impure.any (hasSub name ·)
      && !as.any (fetch t.regs · matches .ptr ..)
    return if pure then some p else none
  | .fault _ => throw "a fault in the proof"
  | _ => return some p

def proofPost (ins : PI) (o : Out Concrete.Priv Unit) (sh : Array Shd) (p : Proof) : Proof :=
  let no := { p with result := some none }
  match o with
  | .stop .. => { p with chk := ins.dst }
  | .next t' _ _ =>
    if ins.dst != 0 && !exactSh (sh.getD ins.dst .exact) then no else
    if !(ins.op matches .br .. || ins.op matches .condbr .. || ins.op matches .switch ..) then p else
    let phis := match c.mp.fns[t'.fn]? with | some (some mf) => (mf.info.phiDsts[mf.blockOf.getD t'.pc 0]?).getD #[] | _ => #[]
    if !phis.all fun r => exactSh (sh.getD (r + 1) .exact) then no else
    let line := (insAt c t').line
    let p := { p with steps := p.steps + (t'.steps - p.entry), entries := p.entries + 1, lines := p.lines.insert line, entry := t'.steps }
    if t'.pc == p.snapPc && t'.regs.size == p.snap.size &&
        (List.range p.snap.size).all (fun i => valEq t'.regs[i]! p.snap[i]!) then
      if p.loaded.toList.any p.stored.contains then no
      else { p with result := some (some (p.lam, p.steps, (p.lines.toArray.qsort (· < ·)))) }
    else
    let p := if p.power == p.lam then
        { p with snapPc := t'.pc, snap := t'.regs, power := 2 * p.power, lam := 0, steps := 0,
                 loaded := {}, stored := {}, lines := ({} : Std.HashSet Nat).insert line }
      else p
    let p := { p with lam := p.lam + 1 }
    if p.entries ≥ maxEntries then no else p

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
        if let some k := Texture.handle? c.tex v then
          match (c.tex[k]?).bind (·.back) with
          | some (l, _, _) => wkeys := wkeys.insert l.alloc
          | none => throw "a write root at a texture no buffer backs"
          continue
        if q.alloc == 0 && q.off ≥ 2 ^ 32 then throw "a write root at a raw GPU address"
        wkeys := wkeys.insert q.alloc
      | _ => throw "a write root that is not a pointer"
  return { p with wkeys }

def taintedCopy (ft : FT) (ins : PI) : Bool :=
  match ins.op with
  | .ext name _ opnds =>
    isMemCopy name && (ft.sh.path.high || [0, 1, 2].any fun i => let s := saOf ft.sh.regs opnds i; !(s.isExact && s.bad.isNone))
  | _ => false

/-- Byte shadows after a tainted `memcpy`/`memmove` of thread memory (`Machine.memcpy`). -/
def taintCopy (ft : FT) (ins : PI) (ms : MemShs) : Except String (MemShs × UInt8) := do
  let .ext name _ opnds := ins.op | return (ms, 0)
  let regs := ft.g.t.regs
  let arg (i : Nat) := opnds.getD i (.const unset)
  let sa := saOf ft.sh.regs opnds
  if [0, 1, 2].any fun i => (sa i).bad.isSome then throw s!"{name} through a poison-like address or length at line {ins.line}"
  let some mf := (c.mp.fns[ft.g.t.fn]?).getD none | throw s!"{name} in a function without a CFG at line {ins.line}"
  let (ms, l) := if ft.sh.path.high || ((sa 0).isExact && (sa 2).isExact) then (ms, 0)
    else taintRoots c.env regs ft.sh.regs ms (opndRoots mf (arg 0))
  let ptr (i : Nat) := match fetch regs (arg i) with | .ptr _ q => if q.off ≥ 0 then some q else none | _ => none
  let .int _ nv := fetch regs (arg 2) | throw s!"{name} length at line {ins.line}"
  let n := nv.toNat
  let (some q1, some q2) := (ptr 1, ptr 0) | throw s!"{name} addresses at line {ins.line}"
  let (some (src, _), some (dst, _)) := (ms.get? q1.alloc, ms.get? q2.alloc) | throw s!"{name} of unknown memory at line {ins.line}"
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
    let bads := match b with | some b => d.bads.insert (o2 + i) b | none => d.bads.erase (o2 + i)
    d := { d.setRange (o2 + i) (o2 + i + 1) 0 y with bads }
  return (ms.modify q2.alloc fun (_, sp) => (d, sp), l)

/-- Address shadow and two element pointers of a `simdgroup_matrix` access. -/
def matAddrs (ft : FT) (esz : Nat) (opnds : Array Opnd) (args : Array Val) (pi : Nat) :
    Except String (Sh × Val × Val) := do
  let (d0, d1) ← match Group.matOffsets (ft.g.t.ctx.tidx % Group.SIMD) esz (args.extract (pi + 1) args.size) with
    | .ok d => pure d | .error f => throw (faultText f)
  let hasTrans : Bool := match args[pi + 1]? with | some (.int ..) => true | _ => false
  let (sr, orr) := cond hasTrans (pi + 1, pi + 2) (pi + 2, pi + 3)
  let sa := saOf ft.sh.regs opnds
  let sh := CollSh.comb (CollSh.comb (sa pi) (sa orr)) (sa sr)
  let sh := cond hasTrans (CollSh.comb sh (sa (pi + 3))) sh
  let p := args.getD pi default
  pure (sh, GroupEval.offsetPtr p d0, GroupEval.offsetPtr p d1)

def preAddrUse (line : Nat) (pa : Path) (a : Sh) : Array Monitor.Finding :=
  match a.bad with
  | some b => if b.kind == Shadow.Kind.gepOob then #[] else match Finding.use? line pa a .address with | some x => #[x] | none => #[]
  | none => #[]

def convPreFnd (ft : FT) (line : Nat) (pa : Path) (a : Sh) (mk : Except String Fnd) : Except String (Array Fnd) := do
  let pre ← convAll c.annotated ft line (preAddrUse line pa a)
  pure (pre.push (← mk))

def pushMis (ft : FT) (line : Nat) (pa : Path) (a : Sh) (ty : Ty) (q : Ptr) (n abase al : Nat) (fs : Array Fnd) : Array Fnd :=
  if al > 1 && (q.off.toNat + abase) % al != 0 then fs.push (misFnd c.env.layout ft.g.t.ctx line pa a ty q.alloc q.off n abase al) else fs

def loadMemSh (ft : FT) (ety : Ty) (q : Ptr) (n line : Nat) (ms : MemShs) (fs : Acc) : FT × Acc × Shd :=
  let s : Shd := match ltree c.env.layout 64 ety 0, ms.get? q.alloc with
    | some lt, some (cell, _) => loadSh cell q.alloc q.off.toNat line lt | _, _ => .one { lvl := .both }
  let fs := if fs.rt then fs else { fs with rt := readsTainted ms q.alloc q.off n }
  (noteOrigin ft line s, fs, s)

def addrTaintStore (ft : FT) (mf? : Option MFn) (aop : Opnd) (a : Sh) (v p : Val)
    (ms : MemShs) (fs : Acc) (checkLvl : Bool := false) : MemShs × Acc :=
  let (ms, mw) := match mf? with | some mf => addrTaint c.env mf ft.g.t.regs ft.sh.regs ft.sh.path aop a ms | none => (taintEverything ms, 2)
  let fs := (nanStore fs v (c.home p)).stamp mw
  (ms, if exactSh (.one a) || (checkLvl && fs.lvl == 0) then fs else { fs with mw := fs.mw + 1 })

def reportStoreBad (ft : FT) (line : Nat) (pa : Path) (alloc space : Nat) (off : Int) (n : Nat)
    (sv : Shd) (lt? : Option LTree) : Except String (Array Fnd × Shd) := do
  let rep := if (space == 1 || space == 2) && sv.summary.bad.isSome then
      match lt? with
      | some lt => reportable (c.env.extent? alloc) space off n sv lt
      | none => some (sv.summary, sv.summary.bad.any fun (b : Bad) => b.kind == Kind.stale)
    else none
  let (out, sv', note) := match rep with
    | some (s, unknown) =>
      let f := (Finding.use? line pa s .store).map fun (f : Monitor.Finding) => if unknown then f.weaken else f
      ((match f with | some f => #[f] | none => #[]), Shd.one { lvl := .both },
       if unknown then "; SUSPECT: the destination tensor's extent is unknown, so the value may land in allocator slack only" else "")
    | none => (#[], sv, "")
  let fnds ← convAll c.annotated ft line out (some alloc)
  pure (fnds.map fun (f : Fnd) => { f with note }, sv')

@[inline] def privAllocSize (pm : Concrete.Priv) (id : Nat) : Nat :=
  ((pm.mem.get? (id - pm.base + firstId)).map (·.size)).getD 0

def privMisPush (ft : FT) (pm : Concrete.Priv) (line : Nat) (pa : Path) (a : Sh) (ty : Ty)
    (q : Ptr) (al : Nat) (alLine : Option Nat) (fs : Array Fnd) : Array Fnd :=
  if al > 1 && q.off % al != 0 then
    let f := misFnd c.env.layout ft.g.t.ctx line pa a ty q.alloc q.off (c.cd.size ty) 0 al
    fs.push { f with allocaLine := alLine, allocaSize := privAllocSize pm q.alloc }
  else fs

def privOobFnd (ctx : ThreadCtx) (w : Bool) (line : Nat) (pa : Path) (a : Sh)
    (id : Nat) (off : Int) (msz al size : Nat) : Fnd :=
  { kind := if w then "oob-write" else "oob-read", line, tg := ctx.tg, lid := ctx.lid,
    rule := "out-of-bounds", alloc := some id, offset := off, bytes := msz,
    allocaLine := some al, allocaSize := size, definite := !pa.high && a.isExact && a.bad.isNone,
    gepLine := (gepOf a).getD 0, approx := a.bad.isNone && a.lvl == .apx }

def reuseAfter : Nat := 64

def privDeadFnd (ft : FT) (pm : Concrete.Priv) (w : Bool) (line : Nat) (pa : Path) (a : Sh)
    (id al n : Nat) (off : Int) (frees : Nat) (defFlag : Bool) : Option Fnd :=
  let t := ft.g.t
  let mine := t.allocs ++ t.stack.foldr (fun fr l => fr.allocs ++ l) []
  let ret := !mine.any (fun | .ptr _ q' => q'.alloc == id | _ => false)
  if !(a.isExact && a.bad.isNone) || (ret && frees > reuseAfter) then none
  else some { kind := if w then "oob-write" else "oob-read", line, tg := t.ctx.tg, lid := t.ctx.lid,
              rule := "dead-object", alloc := some id, offset := off, bytes := n,
              allocaLine := some al, allocaSize := privAllocSize pm id, definite := defFlag, afterReturn := ret }

def elemLoad (ft : FT) (a : Sh) (ety : Ty) (p : Val) (line : Nat) (ms : MemShs) (fs : Acc) :
    Except String (FT × Acc × Shd × Option Loc) := do
  let pa := ft.sh.path; let n := c.cd.size ety
  let .ptr _ q := p | throw "load address"
  if nanLoad c.env.layout fs ety (c.home p) then throw s!"load of NaN bits at line {line}"
  if !c.shared.contains q.alloc || q.off.natAbs ≥ wildOff || (c.view q.alloc).isSome then
    throw s!"access of null, unknown or wild memory at line {line}"
  match sharedAcc c q n with
  | none =>
    let new ← convPreFnd c ft line pa a (accessFnd ft.g.t.ctx "oob-read" line pa a q n)
    pure (ft, { fs with fs := fs.fs ++ new }, taintedSh, none)
  | some i =>
    let (out, taint) := addrUse false line pa a #[]
    let new := pushMis c ft line pa a ety q n i.abase n (← convAll c.annotated ft line out (gep := gepOf a) (acc := some (q, n)))
    let (ft, fs, s) := loadMemSh c ft ety q n line ms fs
    let ft := { ft with rtaint := pa.high || taint }
    let l ← match GroupEval.locOf p with | .ok l => pure l | .error f => throw (faultText f)
    pure (ft, { fs with fs := fs.fs ++ new }, if taint then s.raise else s, some l)

def elemStore (ft : FT) (a : Sh) (aop : Opnd) (ety : Ty) (v : Val) (sv : Shd) (p : Val)
    (line : Nat) (ms : MemShs) (fs : Acc) : Except String (MemShs × Acc × Option (List (Loc × ByteArray))) := do
  let pa := ft.sh.path
  let (ms, fs) := addrTaintStore c ft ((c.mp.fns[ft.g.t.fn]?).getD none) aop a v p ms fs
  let n := c.cd.size ety
  let .ptr _ q := p | throw "store address"
  if !c.shared.contains q.alloc || q.off.natAbs ≥ wildOff || (c.view q.alloc).isSome then
    throw s!"access of null, unknown or wild memory at line {line}"
  match sharedAcc c q n with
  | none =>
    let new ← convPreFnd c ft line pa a (accessFnd ft.g.t.ctx "oob-write" line pa a q n)
    pure (ms, { fs with fs := fs.fs ++ new }, none)
  | some i =>
    if !c.inInit && i.space == 2 then
      let new ← convPreFnd c ft line pa a (constWriteFnd ft.g.t.ctx line pa a q n)
      pure (ms, { fs with fs := fs.fs ++ new }, none)
    else
    let (out, taint) := addrUse true line pa a #[]
    let new := pushMis c ft line pa a ety q n i.abase n (← convAll c.annotated ft line out (gep := gepOf a) (acc := some (q, n)))
    let sv := if taint || pa.high then sv.raise else sv
    let some lt := ltree c.env.layout 64 ety 0 | throw s!"simdgroup_matrix element type at line {line}"
    let (new', sv) ← reportStoreBad c ft line pa q.alloc i.space q.off n sv (some lt)
    let ms := match ms.get? q.alloc with | some _ => ms.modify q.alloc fun (cell, sp) => (storeSh sv q.off.toNat cell lt, sp) | none => taintEverything ms
    let ss ← match GroupEval.locAt c.cd p n true >>= fun l => c.cd.enc ety v >>= GroupEval.storeOf l n with
      | .ok ss => pure ss | .error f => throw s!"{faultText f} at line {line}"
    pure (ms, { fs with fs := fs.fs ++ (new ++ new') }, some ss)

def hasPoison : Val → Bool
  | .poison _ => true | .vec es => es.any (· matches .poison _) | _ => false

def ovfMsg (op : BinOp) (fl : Flags) (w : Nat) (vec : Bool) (x y : UInt64) : String :=
  let (nsw, nuw, a, b, top) := (fl.contains "nsw", fl.contains "nuw", x.toNat, y.toNat, 2 ^ w)
  match op with
  | .add => if !vec && nsw then "add nsw/nuw overflow" else if nuw && a + b ≥ top then "add nuw overflow" else "add nsw overflow"
  | .sub => if nuw && a < b then "sub nuw overflow" else "sub nsw overflow"
  | .mul => if nuw && a * b ≥ top then "mul nuw overflow" else "mul nsw overflow"
  | .shl => if b ≥ w then s!"shl by {b} >= {w}" else if nuw && a * 2 ^ b ≥ top then "shl nuw overflow" else "shl nsw overflow"
  | .lshr => if b ≥ w then s!"lshr by {b} >= {w}" else "lshr exact lost bits"
  | .ashr => if b ≥ w then s!"ashr by {b} >= {w}" else "ashr exact lost bits"
  | .udiv => "udiv exact has remainder" | .sdiv => "sdiv exact has remainder" | _ => ""

def pyBits (ops : Ops Concrete.Priv) (regs : Array Val) (op : POp) (v : Val) : Option (Val × Array String) :=
  let lanes : Val → Array Val | .vec es => es | x => #[x]
  let back (es : Array Val) := match v with | .vec _ => .vec es | _ => es.getD 0 v
  let byLane (xs : Array (Array Val)) (f : Nat → Array Val → Option (Val × String)) : Option (Val × Array String) := do
    let rs := lanes v
    if xs.any (·.size != rs.size) then none
    let out ← (List.range rs.size).toArray.mapM fun i => match rs[i]! with
      | .poison (.int w) => f w (xs.map (·[i]!)) | .poison _ => none | r => some (r, "")
    return (back (out.map (·.1)), out.map (·.2))
  match op with
  | .ibin bop fl ty a b =>
    let (x, y) := (fetch regs a, fetch regs b)
    if hasPoison x || hasPoison y then none else
    match ops.ibin bop [] ty x y with
    | .ok r => byLane #[lanes x, lanes y, lanes r] fun w xs => match xs with
      | #[.int _ p, .int _ q, r] => some (match r with | .poison _ => .int w 0 | r => r, ovfMsg bop fl w (v matches .vec _) p q)
      | _ => none
    | .error _ => none
  | .cast co _ _ _ a _ =>
    if !(co == .fptosi || co == .fptoui) then none else
    byLane #[lanes (fetch regs a)] fun w xs => match xs with
      | #[.flt k x] => some (.int w ((AIRLean.Sem.Float.truncI k x).elim 0 (AIRLean.Sem.Float.intBits w)),
          if co == .fptosi then "fptosi out of range" else "fptoui out of range")
      | _ => none
  | .ext name _ as =>
    let x := lanes ((as[0]?.map (fetch regs)).getD v)
    if name.startsWith "llvm.abs." then byLane #[x] fun _ xs => match xs with | #[.int w b] => some (.int w b, "llvm.abs of INT_MIN") | _ => none
    else if name.startsWith "llvm.ctlz." || name.startsWith "llvm.cttz." then
      byLane #[x] fun _ xs => match xs with
        | #[.int w _] => some (.int w w.toUInt64, if name.startsWith "llvm.ctlz." then "ctlz(0) is poison" else "cttz(0) is poison")
        | _ => none
    else none
  | _ => none

def tagOvf (line : Nat) (msgs : Array String) (tab : Array String) (s : Shd) : Shd × Array String :=
  let one (tab : Array String) (x : Sh) (m : String) : Sh × Array String := match x.bad with
    | some b =>
      if b.kind != .overflow || b.line != line || b.loc.isSome || m.isEmpty then (x, tab) else
      let (i, tab) := match tab.idxOf? m with | some i => (i, tab) | none => (tab.size, tab.push m)
      ({ x with bad := some { b with loc := some (i, 0, 0) } }, tab)
    | none => (x, tab)
  match s with
  | .one x => let (x, tab) := one tab x (msgs.getD 0 ""); (.one x, tab)
  | .many xs =>
    let (ys, tab) := (List.range xs.size).foldl (fun (ys, tab) i => match xs[i]! with
      | .one x => let (y, tab) := one tab x (msgs.getD i ""); (ys.push (.one y), tab)
      | y => (ys.push y, tab)) (#[], tab)
    (.many ys, tab)

def spunOut (cap : Option Nat) (op : POp) (o : Out Concrete.Priv Unit) : Bool :=
  match cap, op, o with
  | some n, .br .., .next t _ _ | some n, .condbr .., .next t _ _ | some n, .switch .., .next t _ _ => t.steps > n
  | _, _, _ => false

def fail (why : String) (ms : MemShs) (fs : Acc) : Res := ⟨.fault (.unsupported why) 0 default, ms, fs, default⟩

def stopMark : String := "interpreter stop: "

def outsideCall (name : String) : String :=
  if name == "airlean.indirect_call" then "indirect call (a function pointer the recording does not resolve)"
  else if name == "airlean.function_table_entry_not_set" then "a visible function table entry the recording has not set, or an index outside the table"
  else s!"external function {name}, defined outside the kernel's AIR (a dynamic library or a linked function the recorder did not record)"

def isOutside (name : String) : Bool :=
  !name.startsWith "air." && !name.startsWith "llvm." && !name.startsWith "__tensorops_impl_" && !name.startsWith "___metal_frexp_"

def prioAt (t : Thread) (line : Nat) : Option Nat :=
  match c.mp.fns[t.fn]? with
  | some (some mf) => some (Eval.prioOf ((Eval.rpoOf (mf.info.graph.map (·.toList))).getD (mf.blockOf.getD t.pc 0) 0) line)
  | _ => none

def tensorGo (ft : FT) (ins : PI) (ms : MemShs) (fs : Acc) : Res :=
  let t := ft.g.t
  match ins.op with
  | .ext name _ opnds =>
  let line := ins.line
  if ft.sh.path.high then fail s!"a tensor operation on a tainted path at line {line}" ms fs else
  if opnds.any (fun o => (shOf ft.sh.regs o).summary.bad.isSome) then fail s!"a poison-like tensor operand at line {line}" ms fs else
  let conv := name.startsWith (Tensor.CONV ++ "run_")
  if !conv && !name.startsWith (Tensor.MM ++ "run") then ⟨.fence 0 .monotonic 0 { ft with tens := true }, ms, fs, ft⟩ else
  let stopY (why : String) (fs : Acc) : Res := ⟨.fault (.unsupported (stopMark ++ why)) line ft, ms, fs, ft⟩
  let ctx := t.ctx
  let tpt := [ctx.dispatchTsz.x, ctx.dispatchTsz.y, ctx.dispatchTsz.z]
  let ntg := ctx.dispatchTsz.x * ctx.dispatchTsz.y * ctx.dispatchTsz.z
  let sgs := (ntg + Tensor.SIMD - 1) / Tensor.SIMD
  let (n, nsh) := match Tensor.runScopeArg? name opnds with
    | some o => (match fetch t.regs o with | .int _ b => b.toNat | _ => 0, (shOf ft.sh.regs o).summary)
    | none => (0, {})
  let model := if conv then (Tensor.convRun? name opnds.size).isSome else (Tensor.runSlots name opnds.size).isSome
  if n > Tensor.SIMD && n % Tensor.SIMD == 0 && n / Tensor.SIMD != sgs then
    let f : Fnd := { kind := "launch-limit", line, tg := ctx.tg, lid := ctx.lid, rule := "tensor-op-scope",
                     definite := !Tensor.isSet nsh, sizes := [n / Tensor.SIMD, sgs] ++ tpt }
    stopY s!"tensor operation: {name} in a threadgroup that does not match its scope (line {line})" { fs with fs := fs.fs.push f }
  else if !model then stopY s!"intrinsic {name} (line {line})" fs
  else if n == 0 || n % Tensor.SIMD != 0 || ntg % Tensor.SIMD != 0 ||
      (n > Tensor.SIMD && ctx.tsz.x * ctx.tsz.y * ctx.tsz.z != n) || (conv && n != ntg) then
    stopY s!"tensor operation: run with a scope of {n} threads in a threadgroup of {ntg} (line {line})" fs
  else match prioAt c t line with
    | none => fail s!"a tensor run outside a function's CFG at line {line}" ms fs
    | some prio =>
      let s := { ft with tens := true, g := { ft.g with t := { t with steps := t.steps + 1 } } }
      ⟨.coll line prio { kind := .sync } #[] s (fun s _ => s), ms, fs, ft⟩
  | _ => fail "tensor operation" ms fs

def fnextRequest (nextF : FT → MemShs → Acc → Res) (ft : FT) (e : ThreadEvent) (ms : MemShs) (fs : Acc) : Res :=
  match GroupEval.request (M := Mem) c.ops c.cd ft.g e with
  | .inr th => nextF { ft with g := th } ms fs
  | .inl (.coll site prio co args s k) =>
    let k' := fun (ft : FT) (out : Out) =>
      let f : Fault := .unsupported s!"collective at line {site} not computed"
      if out.approx then cont' ft fun g => { k g out with stage := .fail f site } else cont' ft fun g => k g out
    ⟨.coll site prio co args (cont ft s) k', ms, fs, ft⟩
  | .inl y => ⟨lift ft y, ms, fs, ft⟩

def fnextFaulted (go : FT → MemShs → Acc → Res) (ft : FT) (ins : PI) (f : Fault) (line : Nat) (acc divs : Array Monitor.Finding)
    (ms : MemShs) (fs : Acc) : Res :=
  match f, ins.op with
  | .oob id off n size w, .load .. | .oob id off n size w, .store .. =>
    match ft.allocas.get? id, acc[0]? with
    | some al, some a =>
      if acc.size != 1 then fail s!"access findings at line {line}" ms fs
      else if off.natAbs ≥ wildOff then fail s!"wild access at line {line}" ms fs
      else
        let x : Fnd := { kind := if w then "oob-write" else "oob-read", line, tg := ft.g.t.ctx.tg, lid := ft.g.t.ctx.lid,
                         rule := "out-of-bounds", alloc := some id, offset := off, bytes := n, allocaLine := some al, allocaSize := size,
                         definite := a.tier == .definite,
                         gepLine := match a.basis with | .access _ s => (gepOf s).getD 0 | _ => 0,
                         approx := match a.basis with | .access _ s => s.bad.isNone && s.lvl == .apx | _ => false }
        let fs := { fs with fs := fs.fs.push x }
        if w then go (skip ft ins none .exact) ms fs
        else match c.zero (match ins.op with | .load ty .. => ty | _ => .void) with
          | .ok z => go (skip ft ins (some z) taintedSh) ms fs | .error _ => fail "zero value" ms fs
    | _, _ => fail s!"stopped at a fault (line {line}): {faultText f}" ms fs
  | .divByZero, .ibin _ _ (.int w) a b | .divOverflow, .ibin _ _ (.int w) a b =>
    if !(fetch ft.g.t.regs a matches .int .. || fetch ft.g.t.regs a matches .wide ..) then fail s!"vector division by zero at line {line}" ms fs else
    let j := (shOf ft.sh.regs a).summary.join (shOf ft.sh.regs b).summary
    let exact := j.isExact && !((j.bad.map (·.taint)).getD false)
    match convAll c.annotated ft line divs with
    | .error why => fail why ms fs
    | .ok xs =>
      let fs := { fs with fs := fs.fs ++ xs.map fun x => { x with definite := x.definite && exact } }
      let r := match f, ins.op, fetch ft.g.t.regs a with
        | .divOverflow, .ibin .sdiv .., x => x | _, _, _ => if okWide w then .wide w 0 0 else .int w 0
      go (skip ft ins (some r) taintedSh) ms fs
  | .dead id w, .load ty a _ | .dead id w, .store ty _ a _ =>
    let t := ft.g.t; let s := (shOf ft.sh.regs a).summary
    match ft.allocas.get? id, fetch t.regs a with
    | some al, .ptr 0 q =>
      if acc.size != 1 || q.off.natAbs ≥ wildOff then fail s!"stopped at a fault (line {line}): {faultText f}" ms fs
      else match privDeadFnd ft ft.g.pm w line ft.sh.path s id al (c.cd.size ty) q.off fs.frees (acc.all (·.tier == .definite)) with
        | none => fail s!"stopped at a fault (line {line}): {faultText f}" ms fs
        | some x =>
          let fs := { fs with fs := fs.fs.push x }
          if w then go (skip ft ins none .exact) ms fs
          else match c.zero ty with | .ok z => go (skip ft ins (some z) taintedSh) ms fs | .error _ => fail "zero value" ms fs
    | _, _ => fail s!"stopped at a fault (line {line}): {faultText f}" ms fs
  | .unreachable, _ => ⟨.done ft, ms, fs, ft⟩
  | .nullDeref false, .ext name _ args =>
    if name == "airlean.function_table_entry_not_set" then
      let x : Fnd := { kind := "oob-read", line, tg := ft.g.t.ctx.tg, lid := ft.g.t.ctx.lid,
                       rule := "null-access", alloc := some 0, offset := 0, bytes := 8, definite := !ft.sh.path.high }
      ⟨.done ft, ms, { fs with fs := fs.fs.push x }, ft⟩
    else if name == "airlean.indirect_call" then
      let a := (shOf ft.sh.regs (args.getD 0 (.const unset))).summary
      let x : Fnd := { kind := "oob-read", line, tg := ft.g.t.ctx.tg, lid := ft.g.t.ctx.lid,
                       rule := "null-access", alloc := some 0, offset := 0, bytes := 8,
                       definite := !ft.sh.path.high && a.isExact && a.bad.isNone, approx := a.bad.isNone && a.lvl == .apx }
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
    else if w == s!"call of @{name}" && isOutside name then
      ⟨.fault (.unsupported (stopMark ++ s!"{outsideCall name} (line {line})")) line ft, ms, fs, ft⟩
    else fail s!"stopped at a fault (line {line}): {faultText f}" ms fs
  | _, _ => fail s!"stopped at a fault (line {line}): {faultText f}" ms fs

def zeroGo (go : FT → MemShs → Acc → Res) (ft : FT) (ty : Ty) (ms : MemShs) (fs : Acc) : Res :=
  if ty matches .void then go (answer ft none) ms fs
  else match c.zero ty with | .ok z => go (answer (setDst ft taintedSh) (some z)) ms fs | .error _ => fail "zero value" ms fs

def fnextLoad (nextF go : FT → MemShs → Acc → Res) (ft : FT) (ins : PI) (ty : Ty) (ptr : Val) (al : Option Nat) (line : Nat) (ms : MemShs) (fs : Acc) : Res :=
  let pa := ft.sh.path
  let a := match ins.op with | .load _ x _ => (shOf ft.sh.regs x).summary | _ => { lvl := .both }
  let n := c.cd.size ty
  match ptr with
  | .ptr as q =>
    let (q, raw) := match rawAcc c ft.g.t.ctx false line pa a q n with
      | some (.inr q') => (q', none) | some (.inl x) => (q, some x) | none => (q, none)
    if let some x := raw then zeroGo c go ft ty ms { fs with fs := fs.fs.push x } else
    let nl := nanLoad c.env.layout fs ty (c.home ptr)
    if let some x := nullFnd? ft.g.t.ctx "oob-read" line pa a q n then
      let x := unboundFnd c ft.g.t.fn (match ins.op with | .load _ o _ => some o | _ => none) x
      zeroGo c go ft ty ms { fs with fs := fs.fs.push x }
    else if !c.shared.contains q.alloc || q.off.natAbs ≥ wildOff then
      fail s!"access of null, unknown or wild memory at line {line}" ms fs else
    match sharedAcc c q n with
    | none =>
      match convPreFnd c ft line pa a (accessFnd ft.g.t.ctx "oob-read" line pa a q n) with
      | .error why => fail why ms fs | .ok new => zeroGo c go ft ty ms { fs with fs := fs.fs ++ new }
    | some i =>
      let (out, taint) := addrUse false line pa a #[]
      match convAll c.annotated ft line out (gep := gepOf a) (acc := some (q, n)) with
      | .error why => fail why ms fs
      | .ok new =>
      let (q, fs) := match c.dx, al with
        | some dx, some al =>
          let elem := ((ltree c.env.layout 64 ty 0).map maxLeaf).getD n
          let (sh, p) := DiffExec.roundShift dx fs.dx (a.isExact && a.bad.isNone) q.off i.abase n i.size elem al
          ({ q with off := q.off - sh }, { fs with dx := p })
        | _, _ => (q, fs)
      let new := match al with | some al => pushMis c ft line pa a ty q n i.abase al new | none => new
      let via := (c.view q.alloc).map fun (h, at_) => (q.alloc, h, at_)
      let q := c.viewOf q
      let (ft, fs, s) := loadMemSh c { ft with via } ty q n line ms fs
      let s := if taint then s.raise else s
      fnextRequest c nextF (setDst { ft with rtaint := pa.high || taint, plain := true, nanLd := if nl then some ty else none } s)
        (.load ty (.ptr as q) al line) ms { fs with fs := fs.fs ++ new }
  | _ => fail "load address" ms fs

def fnextStore (nextF go : FT → MemShs → Acc → Res) (ft : FT) (ins : PI) (ty : Ty) (v ptr : Val) (al : Option Nat) (line : Nat) (ms : MemShs) (fs : Acc) (mf? : Option MFn) : Res :=
  let pa := ft.sh.path
  let (vo, po) := match ins.op with | .store _ x p _ => (x, p) | _ => (Opnd.const unset, Opnd.const unset)
  let a := (shOf ft.sh.regs po).summary
  let (ms, fs) := addrTaintStore c ft mf? po a v ptr ms fs (checkLvl := true)
  let n := c.cd.size ty
  match ptr with
  | .ptr as q =>
    let (q, raw) := match rawAcc c ft.g.t.ctx true line pa a q n with
      | some (.inr q') => (q', none) | some (.inl x) => (q, some x) | none => (q, none)
    if let some x := raw then go (answer ft none) ms { fs with fs := fs.fs.push x } else
    if let some x := nullFnd? ft.g.t.ctx "oob-write" line pa a q n then
      let x := unboundFnd c ft.g.t.fn (match ins.op with | .store .. => some po | _ => none) x
      go (answer ft none) ms { fs with fs := fs.fs.push x }
    else if !c.shared.contains q.alloc || q.off.natAbs ≥ wildOff then
      fail s!"access of null, unknown or wild memory at line {line}" ms fs else
    match sharedAcc c q n with
    | none =>
      match convPreFnd c ft line pa a (accessFnd ft.g.t.ctx "oob-write" line pa a q n) with
      | .error why => fail why ms fs | .ok new => go (answer ft none) ms { fs with fs := fs.fs ++ new }
    | some i =>
      if !c.inInit && i.space == 2 then
        match convPreFnd c ft line pa a (constWriteFnd ft.g.t.ctx line pa a q n) with
        | .error why => fail why ms fs | .ok new => go (answer ft none) ms { fs with fs := fs.fs ++ new }
      else
      let (out, taint) := addrUse true line pa a #[]
      match convAll c.annotated ft line out (gep := gepOf a) (acc := some (q, n)) with
      | .error why => fail why ms fs
      | .ok new =>
      let new := match al with | some al => pushMis c ft line pa a ty q n i.abase al new | none => new
      let sv := let s := shOf ft.sh.regs vo; if taint || pa.high then s.raise else s
      let lt? := ltree c.env.layout 64 ty 0
      match reportStoreBad c ft line pa q.alloc i.space q.off n sv lt? with
      | .error why => fail why ms fs
      | .ok (new', sv) =>
      let via := (c.view q.alloc).map fun (h, at_) => (q.alloc, h, at_)
      let q := c.viewOf q
      let ms := match lt?, ms.get? q.alloc with
        | some lt, some _ => ms.modify q.alloc fun (cell, sp) => (storeSh sv q.off.toNat cell lt, sp)
        | _, _ => taintEverything ms
      fnextRequest c nextF { ft with via, rtaint := pa.high || taint, plain := false } (.store ty v (.ptr as q) al line) ms
        { fs with fs := fs.fs ++ (new ++ new') }
  | _ => fail "store address" ms fs

def fnextAtomicNoteAdd32 (ft : FT) (fs : Acc) (op : AtomicOp) (airOp : String) (fk : Option FKind)
    (w line : Nat) (i : AInfo) (q : Ptr) : FT × Acc :=
  let l : Loc := ⟨i.space, q.alloc, q.off.toNat⟩
  let add32 := match op with
    | .air name => airOp == "add" && fk.isNone && w == 32 && (name.splitOn ".")[2]? == some "global"
    | _ => false
  if !add32 then (ft, fs) else
  let last := ft.lastAdd
  let ft := { ft with lastAdd := some (l, line) }
  match last with
  | some (l0, line0) =>
    if !(l0.alloc == l.alloc && l0.off + 4 == l.off) || (l0.off + i.abase) % 8 != 0 || i.space != 1 then (ft, fs) else
    let key := (l.alloc, l0.off); let me := (ft.g.t.ctx.tg, ft.g.t.ctx.lid)
    let seen := (fs.emu64.get? key).getD #[]
    if seen.contains me then (ft, fs) else
    let seen := seen.push me
    let fs := { fs with emu64 := fs.emu64.insert key seen }
    if seen.size != 2 then (ft, fs) else
    let f : Fnd := { kind := "atomic64-emulation", line, tg := me.1, lid := me.2, rule := "", definite := false,
                     other := some seen[0]!, alloc := some l.alloc, offset := l0.off, bytes := 8, lowLine := line0 }
    (ft, { fs with fs := fs.fs.push f })
  | none => (ft, fs)

def fnextAtomicExp (eO : Option Opnd) (vals : Array Val) (ms : MemShs) (n line : Nat) (leaf : LTree) :
    Except String (Option (Nat × Nat × Sh)) :=
  let bad := .error s!"compare-exchange's expected value at line {line}"
  match eO, vals[0]? with
  | none, _ => .ok none
  | some _, some (Val.ptr _ e) => match ms.get? e.alloc with
    | some (ec, esp) =>
      if e.off < 0 || e.off.toNat + n > ec.size || esp == 1 || esp == 2 then bad
      else
        let es := (loadSh ec e.alloc e.off.toNat line leaf).summary
        if es.bad.isSome then .error s!"compare-exchange of a poison-like value at line {line}"
        else .ok (some (e.alloc, e.off.toNat, es))
    | none => bad
  | _, _ => bad

def fnextAtomicOob (go : FT → MemShs → Acc → Res) (ft : FT) (op : AtomicOp) (vals : Array Val)
    (line : Nat) (ms : MemShs) (fs : Acc) (pa : Path) (a : Sh) (q : Ptr) (writes : Bool)
    (airOp : String) (eO : Option Opnd) (ret : Option Ty) (fk : Option FKind) (n : Nat) (leaf : LTree) : Res :=
  let add32 := n == 4 && fk.isNone && match op with | .air name => airOp == "add" && (name.splitOn ".")[2]? == some "global" | _ => false
  let ft := if add32 then { ft with lastAdd := none } else ft
  match ret, eO, accessFnd ft.g.t.ctx (if writes then "oob-write" else "oob-read") line pa a q n with
  | some rt, none, .ok x => zeroGo c go ft rt ms { fs with fs := fs.fs.push x }
  | some rt@(.int _), some _, .ok x | some rt@(.float _), some _, .ok x =>
    match vals[0]?, c.zero rt with
    | some (Val.ptr 0 e), .ok z =>
      match ms.get? e.alloc, c.ops.load ft.g.pm rt (.ptr 0 e) none with
      | some (ec, _), .ok ev =>
        let okExp := (ft.g.pm.base ≤ e.alloc && e.alloc < ft.g.pm.base + Concrete.privMax) &&
          !(e.off < 0) && !(e.off.toNat + n > ec.size) && (loadSh ec e.alloc e.off.toNat line leaf).summary.bad.isNone
        if !okExp then fail s!"compare-exchange's expected value at line {line}" ms fs else
        let fs := { fs with fs := fs.fs.push x }
        let fs := if fs.rt then fs else { fs with rt := readsTainted ms e.alloc e.off n }
        if (match ev with | .int _ v => v == 0 | .flt _ v => v == 0 | _ => false) then
          go (answer (setDst ft taintedSh) (some z)) ms fs
        else match c.ops.store ft.g.pm rt z (.ptr 0 e) none with
          | .ok pm =>
            let ms := ms.modify e.alloc fun (ec, esp) => (storeSh (writeSh ft.sh.path taintedSh) e.off.toNat ec leaf, esp)
            go (answer (setDst { ft with g := { ft.g with pm } } taintedSh) (some z)) ms fs
          | .error _ => fail s!"compare-exchange's expected value at line {line}" ms fs
      | _, _ => fail s!"compare-exchange's expected value at line {line}" ms fs
    | _, _ => fail s!"atomic out of bounds at line {line}" ms fs
  | _, _, _ => fail s!"atomic out of bounds at line {line}" ms fs

def fnextAtomicTail (nextF : FT → MemShs → Acc → Res) (ft : FT) (ins : PI) (op : AtomicOp)
    (ty : Ty) (as : Nat) (q : Ptr) (vals : Array Val) (line : Nat) (ms : MemShs) (fs : Acc)
    (pa : Path) (a sv sc : Sh) (aout : Array Monitor.Finding) (taint isCoh : Bool)
    (airOp : String) (cO eO : Option Opnd) (cohTy : Option Ty) (fk : Option FKind)
    (w n cohScope : Nat) (leaf : LTree) (i : AInfo) (cell : MemSh) : Res :=
  let (ft, fs) := fnextAtomicNoteAdd32 ft fs op airOp fk w line i q
  match fnextAtomicExp eO vals ms n line leaf with
  | .error why => fail why ms fs
  | .ok exp =>
  let rt (a : Nat) (o : Int) (fs : Acc) := if fs.rt then fs else { fs with rt := readsTainted ms a o n }
  let fs := rt q.alloc q.off (match exp with | some (a, o, _) => rt a o fs | none => fs)
  match convAll c.annotated ft line aout (gep := gepOf a) with
  | .error why => fail why ms fs
  | .ok gfs =>
  let fs := { fs with fs := pushMis c ft line pa a (cohTy.getD (.int w)) q n i.abase n (fs.fs ++ gfs) }
  let osh := (loadSh cell q.alloc q.off.toNat line leaf).summary
  let ft := noteOrigin ft line (.one osh) false
  let nv := match exp with | some (_, _, es) => comb sv es | none => if cO.isSome then comb sv sc else sv
  let storeOnly := airOp == "store"
  let ns := let s := if storeOnly then nv else comb nv osh; if taint then s.raise else s
  match reportStoreBad c ft line pa q.alloc i.space q.off n (.one ns) (some leaf) with
  | .error why => fail why ms fs
  | .ok (fnds, ns') =>
  let sem : RaceDet.Sem := match ins.op with
    | .atomicrmw _ o .. | .cmpxchg o .. => (llvmOrd o, 3, 3, true)
    | .sync _ _ as _ =>
      if isCoh then (0, cohScope, 0, false)
      else match airOp with | "load" => airSem as 1 2 3 | "cmpxchg" => airSem as 3 5 6 | _ => airSem as 2 3 4
    | _ => (4, 1, 0, true)
  let p : PendAt := { alloc := q.alloc, off := q.off.toNat, n, space := i.space, osh, ns := ns'.summary, fnds, storeOnly,
                      dst := ft.g.t.pending, fk, back := exp.map fun (a, o, _) => (a, o), taint, sem,
                      cmpTaint := (cO.isSome || exp.isSome) && !(exactSh (.one osh) && exactSh (.one ((exp.map (·.2.2)).getD sc))) }
  fnextRequest c nextF { ft with pendAt := some p, rtaint := false, plain := false } (.atomic op ty (.ptr as q) vals line) ms fs

def fnextAtomicPtr (nextF go : FT → MemShs → Acc → Res) (ft : FT) (ins : PI) (op : AtomicOp)
    (ty : Ty) (as : Nat) (q : Ptr) (vals : Array Val) (line : Nat) (ms : MemShs) (fs : Acc)
    (pa : Path) (a sv sc : Sh) (aout : Array Monitor.Finding) (taint writes isCoh : Bool)
    (airOp : String) (cO eO : Option Opnd) (cohTy ret : Option Ty) (fk : Option FKind)
    (w n cohScope : Nat) (leaf : LTree) : Res :=
  if (c.view q.alloc).isSome then fail s!"atomic on a view of an MTLBuffer at line {line}" ms fs else
  match sharedAcc c q (max n 1), ms.get? q.alloc with
  | none, some _ => fnextAtomicOob c go ft op vals line ms fs pa a q writes airOp eO ret fk n leaf
  | none, _ | _, none => fail s!"atomic out of bounds at line {line}" ms fs
  | some i, some (cell, _) =>
    if !c.inInit && writes && i.space == 2 then
      match ret, constWriteFnd ft.g.t.ctx line pa a q n with
      | some rt, .ok x => zeroGo c go ft rt ms { fs with fs := fs.fs.push x }
      | _, _ => fail s!"atomic write to constant memory at line {line}" ms fs
    else fnextAtomicTail c nextF ft ins op ty as q vals line ms fs pa a sv sc aout taint isCoh airOp cO eO cohTy fk w n cohScope leaf i cell

def fnextAtomic (nextF go : FT → MemShs → Acc → Res) (ft : FT) (ins : PI) (op : AtomicOp) (ty : Ty) (ptr : Val) (vals : Array Val) (line : Nat) (ms : MemShs) (fs : Acc) : Res :=
  let regs := ft.sh.regs; let pa := ft.sh.path
  let airOp := match op with
    | .air name => if GroupEval.isCoherentLoad name then "load" else if GroupEval.isCoherentStore name then "store" else (name.splitOn ".")[3]?.getD ""
    | _ => ""
  let isCoh := match op with | .air name => GroupEval.isCoherentLoad name || GroupEval.isCoherentStore name | _ => false
  let cohScope := match op with | .air name => GroupEval.coherentScope name | _ => 2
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
  let a := sh (some pO)
  let gepOob := match a.bad with | some b => b.kind == Shadow.Kind.gepOob | none => false
  if (a.bad.isSome && !gepOob) || !exactSh (.one (sh eO)) then fail s!"atomic through a poison-like or non-exact address at line {line}" ms fs else
  let writes := airOp != "load"
  let (ms, fs) := if !writes || exactSh (.one a) then (ms, fs) else
    let (ms, mw) := match (c.mp.fns[ft.g.t.fn]?).getD none with
      | some mf => addrTaint c.env mf ft.g.t.regs regs pa pO a ms | none => (taintEverything ms, 2)
    (ms, { fs with mw := fs.mw + 1 }.stamp mw)
  let (aout, ataint) := addrUse writes line pa a #[]
  let taint := pa.high || ataint
  let (sv, sc) := (sh vO, sh cO)
  if sv.bad.isSome || sc.bad.isSome then fail s!"atomic on a poison-like value at line {line}" ms fs else
  let width : Option Val → Nat | some (.int w _) => w | some (.flt k _) => k.bits | _ => 0
  let cohTy : Option Ty := match op with
    | .air name =>
      if GroupEval.isCoherentLoad name then some ty
      else if GroupEval.isCoherentStore name then GroupEval.valTyOf (vals[0]?.getD default)
      else (GroupEval.vecAtomicTy? ((name.splitOn ".").getLastD "")).map fun (vn, ety) => .vec vn ety
    | _ => none
  let fk : Option FKind := match cohTy, op, ty with
    | some (.float k), _, _ => some k | some _, _, _ => none
    | none, .rmw .., .float k => some k
    | none, .cmpxchg .., _ => match (vals[0]? : Option Val) with | some (.flt k _) => some k | _ => none
    | none, .air name, _ => GroupEval.fkindOf ((name.splitOn ".").getLastD "")
    | _, _, _ => none
  let w := match cohTy, op with
    | some ct, _ => c.cd.size ct * 8
    | none, .rmw .. => match ty with | .int w => w | .float k => k.bits | _ => 0
    | none, .cmpxchg .. => width vals[0]?
    | none, .air name => match fk with | some k => k.bits | none => (((name.splitOn ".").getLastD "").drop 1).toString.toNat?.getD 0
  let n := w / 8
  let leaf : LTree := (cohTy.bind fun ct => ltree c.env.layout 64 ct 0).getD (.leaf 0 n fk.isNone)
  match ptr with
  | .ptr as q =>
    let ret : Option Ty := match ins.op with
      | .atomicrmw _ _ ty _ _ => some ty | .cmpxchg _ _ _ ty _ _ _ => some ty | .sync _ ret _ _ => some ret | _ => none
    fnextAtomicPtr c nextF go ft ins op ty as q vals line ms fs pa a sv sc aout taint writes isCoh airOp cO eO cohTy ret fk w n cohScope leaf
  | _ => fail "atomic address" ms fs

def fnextTexCall (go : FT → MemShs → Acc → Res) (ft : FT) (ins : PI) (name : String) (ty : Ty) (args : Array Val) (line : Nat) (ms : MemShs) (fs : Acc) : Res :=
  let opnds := match ins.op with | .ext _ _ as => as | _ => #[]
  let pa := ft.sh.path; let zero (t : Ty) := (c.zero t).toOption; let ctx := ft.g.t.ctx
  match Texture.call c.tex fs.tex ms name (c.env.layout.resolve ty) args (opnds.map (shOf ft.sh.regs)) pa.high zero ctx.tidx ctx.tg ctx.lid line with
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
    let y : Yield FT Mem := .load (GroupEval.stateLoc l) n line (cont ft ft.g) fun ft bs => match upd bs with
      | .ok (newBs, v?, s) =>
        let th := match v? with | some v => { ft.g with stage := .storesRet [(l, newBs)] line (some v) } | none => { ft.g with stage := .stores [(l, newBs)] line }
        cont' (setDst { ft with quiet := true } s) fun _ => th
      | .error why => cont' ft fun g => GroupEval.failed g (.unsupported s!"{why} at line {line}") line
    ⟨y, o.ms, fs, ft⟩

def fnextMatLoad (nextF : FT → MemShs → Acc → Res) (ft : FT) (ins : PI) (ty : Ty) (args : Array Val) (line : Nat) (ms : MemShs) (fs : Acc) : Res :=
  let opnds := match ins.op with | .ext _ _ as => as | _ => #[]
  let r : Except String Res := do
    let .vec n ety := ty | throw s!"simdgroup_matrix load type at line {line}"
    let (a, p0, p1) ← matAddrs ft (c.cd.size ety) opnds args 0
    let (ft, fs, s0, l0) ← elemLoad c ft a ety p0 line ms fs
    let (ft, fs, s1, l1) ← elemLoad c ft a ety p1 line ms fs
    let und : Shd := .one { bad := some { kind := .undef, line } }
    let ft := setDst ft (.many (#[s0, s1] ++ Array.replicate (n - 2) und))
    let z ← match c.zero ety with | .ok z => pure z | .error _ => throw "zero value"
    let (rest, got) := match l0, l1 with
      | some a, some b => ([a, b], #[]) | some a, none => ([a], #[]) | none, some b => ([b], #[z]) | none, none => ([], #[z, z])
    pure (nextF { ft with g := { ft.g with stage := .matSync line (.mload ety n line rest got) } } ms fs)
  match r with | .ok res => res | .error why => fail why ms fs

def fnextMatStore (go : FT → MemShs → Acc → Res) (ft : FT) (ins : PI) (args : Array Val) (line : Nat) (ms : MemShs) (fs : Acc) : Res :=
  let opnds := match ins.op with | .ext _ _ as => as | _ => #[]
  let r : Except String (FT × MemShs × Acc × List (Loc × ByteArray)) := do
    let .vec es := args.getD 0 default | throw s!"simdgroup_matrix store value at line {line}"
    let some ety := es[0]? >>= Group.leafTy | throw s!"simdgroup_matrix store value at line {line}"
    let (a, p0, p1) ← matAddrs ft (c.cd.size ety) opnds args 1
    let sv := shOf ft.sh.regs (opnds.getD 0 (.const unset))
    let ft := { ft with g := { ft.g with matSync := true }, rtaint := ft.sh.path.high || (addrUse true line ft.sh.path a #[]).2 }
    let aop := opnds.getD 1 (.const unset)
    let (ms, fs, w0) ← elemStore c ft a aop ety (es.getD 0 default) (sv.get 0) p0 line ms fs
    let (ms, fs, w1) ← elemStore c ft a aop ety (es.getD 1 default) (sv.get 1) p1 line ms fs
    pure (ft, ms, fs, w0.getD [] ++ w1.getD [])
  match r with
  | .ok (ft, ms, fs, ss) => match GroupEval.storesY (M := Mem) ft.g line ss with | .inl y => ⟨lift ft y, ms, fs, ft⟩ | .inr th => go { ft with g := th } ms fs
  | .error why => fail why ms fs

def fnextCall (nextF go : FT → MemShs → Acc → Res) (ft : FT) (ins : PI) (e : ThreadEvent) (args : Array Val) (ms : MemShs) (fs : Acc) : Res :=
  match e with
  | .call name ty _ line =>
    if isOutside name then ⟨.fault (.unsupported (stopMark ++ s!"{outsideCall name} (line {line})")) line ft, ms, fs, ft⟩
    else if name.startsWith "air.simdgroup_matrix_8x8_load" then fnextMatLoad c nextF ft ins ty args line ms fs
    else if name.startsWith "air.simdgroup_matrix_8x8_store" then fnextMatStore c go ft ins args line ms fs
    else if args.any (Texture.isHandle c.tex) || Texture.isTexCallName name then fnextTexCall c go ft ins name ty args line ms fs
    else if Render.isDiscardFragment name then
      if ty == .void then ⟨.done ft, ms, fs, ft⟩ else fail s!"{name}: non-void render intrinsic" ms fs
    else if Render.isMeshIntrinsic name then
      if ty == .void then go (answer ft none) ms fs else fail s!"{name}: non-void render intrinsic" ms fs
    else if Raytracing.isHandleCall name then
      match Raytracing.checkNoCustomIft c.rtHandles name args with
      | .error why => fail why ms fs
      | .ok () =>
        if name.startsWith "air.reset_intersection_query." then go (answer ft none) ms fs
        else match c.zero ty with | .ok z => go (answer (setDst ft (.one { lvl := .apx })) (some z)) ms fs | .error f => fail (faultText f) ms fs
    else if name.startsWith "air.is_function_constant_defined" then
      match (args[0]? : Option Val) with
      | some (.ptr _ q) => match c.fcDefined.get? q.alloc with
        | some b => go (answer (setDst ft .exact) (some (.int 1 (if b then 1 else 0)))) ms fs
        | none => fail s!"{name}: unknown function constant at line {line}" ms fs
      | _ => fail s!"{name}: operand at line {line}" ms fs
    else if isFrexp name || isSincos name then
      let opnds := match ins.op with | .ext _ _ as => as | _ => #[]
      let s0 := shOf ft.sh.regs (opnds.getD 0 (.const unset))
      let rsh : Shd := if isSincos name || frexpNonNormal (args.getD 0 default) || (Concrete.kindOf? ty == some .double) then .one s0.summary.approx else s0
      let a := (shOf ft.sh.regs (opnds.getD 1 (.const unset))).summary
      let n := if isFrexp name then frexpStoreBytes (args.getD 0 default) else sincosStoreBytes (args.getD 0 default)
      match args.getD 1 default with
      | .ptr _ q =>
        let isConst := !c.inInit && match sharedAcc c q n with | some i => i.space == 2 | none => false
        if c.shared.contains q.alloc && ((sharedAcc c q n).isNone || isConst) && q.off.natAbs < wildOff && (c.view q.alloc).isNone then
          let fndRes := if isConst then constWriteFnd ft.g.t.ctx line ft.sh.path a q n else accessFnd ft.g.t.ctx "oob-write" line ft.sh.path a q n
          match fndRes with
          | .error why => fail why ms fs
          | .ok x =>
            let retVal : Except String Val :=
              if isFrexp name then match Concrete.frexpVal c.env.layout name ty (args.getD 0 default) with | .ok (mv, _, _) => .ok mv | .error f => .error (faultText f)
              else match Concrete.sincosVal c.env.layout c.cd.ftz name ty (args.getD 0 default) with | .ok (sv, _, _) => .ok sv | .error f => .error (faultText f)
            match retVal with
            | .error why => fail why ms fs
            | .ok rv => go (answer (setDst ft rsh) (some rv)) ms { fs with fs := fs.fs.push x }
        else match memWrites c ft ins args ms true with
          | .ok ms => fnextRequest c nextF { setDst ft rsh with rtaint := false, plain := false } e ms (nanCopy fs ins args)
          | .error why => fail why ms fs
      | _ => fail s!"{name} destination at line {line}" ms fs
    else if !c.inInit && (name.startsWith "llvm.memcpy" || name.startsWith "llvm.memmove" || name.startsWith "llvm.memset") &&
        (match (args[0]? : Option Val), GroupEval.natArg args[2]? with
          | some (.ptr _ q), some n => n > 0 && (match sharedAcc c q n with | some i => i.space == 2 | none => false) | _, _ => false) then
      let opnds := match ins.op with | .ext _ _ as => as | _ => #[]
      let a := ((shOf ft.sh.regs (opnds.getD 0 (.const unset))).summary).join (shOf ft.sh.regs (opnds.getD 2 (.const unset))).summary
      match (args[0]? : Option Val), GroupEval.natArg args[2]? with
      | some (.ptr _ q), some n => match constWriteFnd ft.g.t.ctx line ft.sh.path a q n with
        | .ok x => go (answer ft none) ms { fs with fs := fs.fs.push x } | .error why => fail why ms fs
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
        let setTaint := name.startsWith "llvm.memset" && (ft.sh.path.high || !(sa 0).isExact || !(sa 2).isExact)
        fnextRequest c nextF { ft with rtaint := setTaint, plain := false } e ms (nanCopy fs ins args)
      | .error why => fail why ms fs
  | _ => fnextRequest c nextF { ft with rtaint := false, plain := false } e ms fs

def elemPrivLoad (ft : FT) (a : Sh) (ety : Ty) (p : Val) (line : Nat) (ms : MemShs) (fs : Acc) :
    Except String (FT × Acc × Val × Shd) := do
  let pa := ft.sh.path; let n := c.cd.size ety; let pm := ft.g.pm
  let .ptr 0 q := p | throw s!"access of null, unknown or wild memory at line {line}"
  if nanLoad c.env.layout fs ety (c.home p) then throw s!"load of NaN bits at line {line}"
  let some al := ft.allocas.get? q.alloc | throw s!"access of null, unknown or wild memory at line {line}"
  if q.off.natAbs ≥ wildOff then throw s!"wild access at line {line}"
  let z ← match c.zero ety with | .ok z => pure z | .error _ => throw "zero value"
  match c.ops.load pm ety p none with
  | .ok v =>
    let (out, taint) := addrUse false line pa a #[]
    let new := privMisPush c ft pm line pa a ety q n (some al) (← convAll c.annotated ft line out (gep := gepOf a) (acc := some (q, n)))
    let (ft, fs, s) := loadMemSh c ft ety q n line ms fs
    pure ({ ft with rtaint := pa.high || taint }, { fs with fs := fs.fs ++ new }, v, if taint then s.raise else s)
  | .error (.oob id off msz size false) =>
    let new ← convPreFnd c ft line pa a (.ok (privOobFnd ft.g.t.ctx false line pa a id off msz al size))
    pure (ft, { fs with fs := fs.fs ++ new }, z, taintedSh)
  | .error (.dead id false) =>
    let some x := privDeadFnd ft pm false line pa a id al n q.off fs.frees (!pa.high)
      | throw s!"stopped at a fault (line {line}): {faultText (.dead id false)}"
    pure (ft, { fs with fs := fs.fs.push x }, z, taintedSh)
  | .error f => throw s!"stopped at a fault (line {line}): {faultText f}"

def elemPrivStore (ft : FT) (a : Sh) (aop : Opnd) (ety : Ty) (v : Val) (sv : Shd) (p : Val)
    (pm : Concrete.Priv) (line : Nat) (ms : MemShs) (fs : Acc) : Except String (Concrete.Priv × MemShs × Acc) := do
  let pa := ft.sh.path
  let (ms, fs) := addrTaintStore c ft ((c.mp.fns[ft.g.t.fn]?).getD none) aop a v p ms fs
  let n := c.cd.size ety
  let .ptr 0 q := p | throw s!"access of null, unknown or wild memory at line {line}"
  let some al := ft.allocas.get? q.alloc | throw s!"access of null, unknown or wild memory at line {line}"
  if q.off.natAbs ≥ wildOff then throw s!"wild access at line {line}"
  match c.ops.store pm ety v p none with
  | .ok pm' =>
    let (out, taint) := addrUse true line pa a #[]
    let new := privMisPush c ft pm' line pa a ety q n (some al) (← convAll c.annotated ft line out (gep := gepOf a) (acc := some (q, n)))
    let sv := if taint || pa.high then sv.raise else sv
    let some lt := ltree c.env.layout 64 ety 0 | throw s!"simdgroup_matrix element type at line {line}"
    let ms := match ms.get? q.alloc with | some _ => ms.modify q.alloc fun (cell, sp) => (storeSh sv q.off.toNat cell lt, sp) | none => taintEverything ms
    pure (pm', ms, { fs with fs := fs.fs ++ new })
  | .error (.oob id off msz size true) =>
    let new ← convPreFnd c ft line pa a (.ok (privOobFnd ft.g.t.ctx true line pa a id off msz al size))
    pure (pm, ms, { fs with fs := fs.fs ++ new })
  | .error (.dead id true) =>
    let some x := privDeadFnd ft pm true line pa a id al n q.off fs.frees (!pa.high)
      | throw s!"stopped at a fault (line {line}): {faultText (.dead id true)}"
    pure (pm, ms, { fs with fs := fs.fs.push x })
  | .error f => throw s!"stopped at a fault (line {line}): {faultText f}"

def fnextPrivMat (go : FT → MemShs → Acc → Res) (ft : FT) (ins : PI) (name : String) (ty : Ty) (opnds : Array Opnd) (ms : MemShs) (fs : Acc) : Res :=
  let line := ins.line; let t := ft.g.t; let args := opnds.map (fetch t.regs)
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
  match r with | .ok (ft, ms, fs) => go ft ms fs | .error why => fail why ms fs

def fnextGoUlp (ft : FT) (ins : PI) (high : Bool) (o : Eval.Out Concrete.Priv Unit) (sh' : TSh) :
    Eval.Out Concrete.Priv Unit × TSh × Std.HashMap Nat SpecUlp.Interval :=
  if c.dx.isSome then (o, sh', {}) else
  let fm := ins.note &&& Eval.noteFastMath != 0
  let needUlp := !ft.ivs.isEmpty || (match ins.op with | .ext name (.float k) _ => (SpecUlp.specUlp name k fm).isSome | _ => false)
  if !needUlp then (o, sh', ft.ivs)
  else match o with
  | .next t' pm a =>
    let ivs0 := ft.ivs
    let ivs1 :=
      if ivs0.isEmpty || ins.op matches .call .. || ins.op matches .ret .. || isIndirectCall ins.op then ({} : Std.HashMap Nat SpecUlp.Interval)
      else
        let m1 := if ins.dst != 0 then ivs0.erase ins.dst else ivs0
        let kill (e : Edge) (m : Std.HashMap Nat SpecUlp.Interval) := if m.isEmpty then m else e.moves.foldl (fun m (d, _) => m.erase d) m
        match ins.op with
        | .br e => kill e m1 | .condbr _ et ef => kill ef (kill et m1)
        | .switch _ ed cs => cs.foldl (fun m (_, e) => kill e m) (kill ed m1) | _ => m1
    if ins.dst == 0 || high then (o, sh', ivs1) else
    let hasIv : Opnd → Bool | .reg r => ivs0.contains r | .const _ => false
    let ivOf : Opnd → Option SpecUlp.Interval
      | op@(.reg r) => match ivs0.get? r with
        | some iv => some iv
        | none => if exactSh (shOf sh'.regs op) then match fetch t'.regs op with | .flt k b => SpecUlp.point k b | _ => none else none
      | .const (.flt k b) => SpecUlp.point k b
      | _ => none
    let insIv : Option SpecUlp.Interval → _ | some iv => (o, sh', ivs1.insert ins.dst iv) | none => (o, sh', ivs1)
    let setExact : Option Val → _
      | some v => (.next { t' with regs := t'.regs.setIfInBounds ins.dst v } pm a,
                   { sh' with regs := sh'.regs.setIfInBounds ins.dst .exact }, ivs1)
      | none => (o, sh', ivs1)
    let evalFptoi (signed : Bool) (w : Nat) (x : Opnd) :=
      if hasIv x then setExact (((ivOf x).bind (SpecUlp.fptoiIv signed w)).map (Val.int w)) else (o, sh', ivs1)
    let ftz := c.cd.ftz
    let evalExt (name : String) (rty : Ty) (args : Array Opnd) :=
      if args.all (fun x => exactSh (shOf sh'.regs x)) then insIv (SpecUlp.evalCall name ftz rty (args.map (fetch t'.regs)) fm)
      else (o, sh', ivs1)
    match ins.op with
    | .ext name rty args =>
      match SpecUlp.airConvertInt? name, rty, args.toList with
      | some (signed, w), .int w', [x] => if w == w' then evalFptoi signed w x else (o, sh', ivs1)
      | _, _, [xa, xb, xc] =>
        if SpecUlp.isFmaName name && (hasIv xa || hasIv xb || hasIv xc) then
          insIv (do SpecUlp.fmaIv ftz (← ivOf xa) (← ivOf xb) (← ivOf xc) |> Option.join)
        else evalExt name rty args
      | _, _, _ => evalExt name rty args
    | .fneg _ _ x => if hasIv x then insIv ((ivOf x).bind SpecUlp.fnegIv) else (o, sh', ivs1)
    | .fbin op fl _ x y => if hasIv x || hasIv y then insIv (do SpecUlp.fbinIv op ftz (← ivOf x) (← ivOf y) fl |> Option.join) else (o, sh', ivs1)
    | .fcmp pred _ _ x y =>
      if hasIv x || hasIv y then setExact (do let b ← SpecUlp.fcmpIv pred (← ivOf x) (← ivOf y); pure (Val.int 1 (if b then 1 else 0))) else (o, sh', ivs1)
    | .cast op _ (.float _) (.int w) x _ => if op == .fptosi || op == .fptoui then evalFptoi (op == .fptosi) w x else (o, sh', ivs1)
    | _ => (o, sh', ivs1)
  | .stop .. => (o, sh', if ins.dst != 0 && !ft.ivs.isEmpty then ft.ivs.erase ins.dst else ft.ivs)

def fnextGoTailMain (nextF go : FT → MemShs → Acc → Res) (ft : FT) (ins : PI)
    (o : Eval.Out Concrete.Priv Unit) (sh' : TSh) (acc divs : Array Monitor.Finding) (ms : MemShs) (fs : Acc) : Res :=
  if spunOut ft.g.stepCap ins.op o then
    let ft := match o with | .next t' pm _ | .stop _ t' pm _ => { ft with g := { ft.g with t := t', pm }, sh := sh' }
    ⟨.fault .budget ins.line ft, ms, fs, ft⟩ else
  match o with
  | .next t' pm _ =>
    let ft1 := { ft with g := { ft.g with t := t', pm }, sh := sh' }
    let fs := match ins.op with
      | .load ty a (some al) | .store ty _ a (some al) => match fetch t'.regs a with
        | .ptr 0 q => { fs with fs := privMisPush c ft1 pm ins.line sh'.path (shOf sh'.regs a).summary ty q al (ft.allocas.get? q.alloc) fs.fs }
        | _ => fs
      | _ => fs
    match ins.op with
    | .store _ v a _ => go ft1 ms (nanStore fs (fetch t'.regs v) (fetch t'.regs a))
    | .ext name _ as =>
      if name == "airlean.indirect_call" then go ft1 ms fs else
      let assumeFalse := name.startsWith "llvm.assume" && (as[0]?.map (fetch t'.regs) matches some (.int _ 0)) &&
        (as[0]?.map fun x => (shOf sh'.regs x).summary.bad.isNone).getD false
      let fs := if !assumeFalse then fs else
        { fs with fs := fs.fs.push { kind := "undef-use", line := ins.line, tg := t'.ctx.tg, lid := t'.ctx.lid, rule := "", definite := false } }
      let args := as.map (fetch t'.regs)
      let fs := if !isOverlappingMemcpy c name args then fs else
        let sa := saOf sh'.regs as
        { fs with fs := fs.fs.push (memcpyOverlapFnd t'.ctx ins.line sh'.path (sa 0) (sa 1) (sa 2)) }
      match memWrites c ft1 ins args ms false with | .ok ms => go ft1 ms (nanCopy fs ins args) | .error why => fail why ms fs
    | .load ty a _ =>
      let fs := if fs.rt then fs else match fetch t'.regs a with
        | .ptr _ q => { fs with rt := readsTainted ms q.alloc q.off (c.cd.size ty) } | _ => { fs with rt := true }
      go (noteOrigin ft1 ins.line (sh'.regs.getD ins.dst .exact)) ms fs
    | .ibin .. | .cast .. => go (if ft1.partRead && !c.ptrLines.contains ins.line then narrow (insFn c t').code ft1 ins else ft1) ms fs
    | .alloca .. =>
      let ft1 := match t'.regs[ins.dst]? with | some (.ptr _ q) => { ft1 with allocas := ft1.allocas.insert q.alloc ins.line } | _ => ft1
      go ft1 ms fs
    | _ => go ft1 ms fs
  | .stop e t' pm _ =>
    let ft := { ft with g := { ft.g with t := t', pm }, sh := sh' }
    match e with
    | .fault f line => fnextFaulted c go ft ins f line acc divs ms fs
    | .done _ => ⟨.done ft, ms, fs, ft⟩
    | .load ty ptr al line => fnextLoad c nextF go ft ins ty ptr al line ms fs
    | .store ty v ptr al line => fnextStore c nextF go ft ins ty v ptr al line ms fs ((c.mp.fns[t'.fn]?).getD none)
    | .barrier simd args prio l =>
      let e := match ins.op with
        | .sync _ _ as _ => if as[0]? matches some (Opnd.reg _) then .barrier simd (args.set! 0 (.int 32 3)) prio l else e
        | _ => e
      fnextRequest c nextF { ft with barTaint := sh'.path.high } e ms fs
    | .simd .. =>
      let args := match ins.op with | .sync _ _ as _ => as | _ => #[]
      let shs := args.map (shOf ft.sh.regs)
      fnextRequest c nextF { ft with collIn := if shs.all exactSh then #[] else shs } e ms fs
    | .atomic op ty ptr vals line => fnextAtomic c nextF go ft ins op ty ptr vals line ms fs
    | .call _ _ args _ => fnextCall c nextF go ft ins e args ms fs
    | .fence .. => fnextRequest c nextF { ft with fence := some (fenceSem ins.op) } e ms fs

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
      else if o matches .next .. && (ins.op matches .br .. || ins.op matches .condbr .. || ins.op matches .switch ..) then
        some (go { ft with g := { ft.g with t := t', pm }, sh := sh' } ms fs)
      else none
    | _, _ => none
  match early with | some res => res | none => fnextGoTailMain c nextF go ft ins o sh' acc divs ms fs

def fnextGoPost (nextF go : FT → MemShs → Acc → Res) (ft : FT) (ins : PI) (high : Bool)
    (o : Eval.Out Concrete.Priv Unit) (sh' : TSh) (ivs' : Std.HashMap Nat SpecUlp.Interval)
    (ms : MemShs) (fs : Acc) (out : Array Monitor.Finding) : Res :=
  let ft := match o with | .next t' pm _ | .stop _ t' pm _ => { ft with g := { ft.g with t := t', pm }, sh := sh', ivs := ivs' }
  let gep := match ins.op with | .load _ a _ | .store _ _ a _ => gepOf (shOf sh'.regs a).summary | _ => none
  let (acc, divs, out) := if out.isEmpty then (#[], #[], out) else
    let (acc, out) := out.partition (·.basis matches .access ..)
    let (divs, out) := out.partition fun f => f.basis matches .div .. || f.basis matches .divOverflow ..
    (acc, divs, out)
  match if out.isEmpty then .ok #[] else convAll c.annotated ft ins.line out (gep := gep) with
  | .error why => fail why ms fs
  | .ok new =>
  let fs := { fs with fs := fs.fs ++ new }
  let start : Bool := ft.proof.isNone && match o with
    | .next t' _ _ =>
      let cap := match ft.g.stepCap with | some n => min n c.cap | none => c.cap
      spunOut (some cap) ins.op o && !(ft.g.stepCap.isSome && t'.steps < c.cap)
    | _ => false
  let tracked := ft.proof.isSome || start
  match (if !tracked then .ok none else match ft.proof, o with
    | some p, _ => .ok (some (proofPost c ins o sh'.regs { p with gated := false }))
    | none, .next t' _ _ => (proofStart c t' high (fs.oobw || fs.fs.any (·.kind == "oob-write"))).map some
    | none, _ => .ok none : Except String (Option Proof)) with
  | .error why => fail why ms fs
  | .ok proof => fnextGoTail c nextF go ft ins o sh' acc divs ms fs tracked proof

def fnextGoStepTrace (ins : PI) (o : Eval.Out Concrete.Priv Unit) (fs : Acc) : Acc :=
  match fs.tr with
  | some w =>
    if w.hit || !w.cur then fs else
    let reg := match o with
      | .next .. =>
        if ins.op matches .ret .. || (match ins.op with | .ext name _ _ => name == "airlean.indirect_call" | _ => false) then 0 else ins.dst
      | .stop e .. => match e with | .load .. | .atomic .. => ins.dst | _ => 0
    { fs with tr := some { w with pend := some (ins.line, reg, w.n0) } }
  | none => fs

def fnextGoStepStamp (o : Eval.Out Concrete.Priv Unit) (mw : Nat) (mw' : UInt8) (fs : Acc) : Acc :=
  let fs := if mw' > fs.lvl || fs.stamped != fs.fs.size then fs.stamp mw' else fs
  if mw == 0 || fs.lvl == 0 || o matches .stop (.store ..) _ _ _ then fs else { fs with mw := fs.mw + mw }

def fnextGoStepOvf (ins : PI) (nanPriv : Option Bool) (o : Eval.Out Concrete.Priv Unit)
    (sh' : TSh) (fs : Acc) : Eval.Out Concrete.Priv Unit × TSh × Acc :=
  match o, ins.op with
  | .next t' pm a, .ibin .. | .next t' pm a, .cast .fptosi .. | .next t' pm a, .cast .fptoui .. | .next t' pm a, .ext .. =>
    let v := t'.regs.getD ins.dst default
    if !hasPoison v then (o, sh', fs) else
    match pyBits c.ops t'.regs ins.op v with
    | some (x, msgs) =>
      let (s, ovf) := tagOvf ins.line msgs fs.ovf (sh'.regs.getD ins.dst .exact)
      (.next { t' with regs := t'.regs.setIfInBounds ins.dst x } pm a, { sh' with regs := sh'.regs.setIfInBounds ins.dst s }, { fs with ovf })
    | none => (o, sh', fs)
  | .next .., .load .. => if nanPriv != some true then (o, sh', fs) else (o, { sh' with regs := sh'.regs.modify ins.dst Shd.approx }, fs)
  | .next t' pm a, .gep _ _ b _ _ =>
    match fetch t'.regs b, t'.regs.getD ins.dst default with
    | .ptr _ pb, .ptr as q =>
      if !gepFar pb q then (o, sh', fs) else
      (.next { t' with regs := t'.regs.setIfInBounds ins.dst (.ptr as ⟨0, wild⟩) } pm a,
       { sh' with regs := sh'.regs.setIfInBounds ins.dst (taintSh (sh'.regs.getD ins.dst .exact)) }, fs)
    | _, _ => (o, sh', fs)
  | _, _ => (o, sh', fs)

def fnextGoStep (nextF go : FT → MemShs → Acc → Res) (ft : FT) (ins : PI)
    (nanPriv : Option Bool) (mw : Nat) (ms : MemShs) (fs : Acc) : Res :=
  let t := ft.g.t; let pre := if taintedCopy ft ins then some (ft, ms) else none
  let (tsh, pm) := (ft.sh, ft.g.pm); let (mw0, high) := (tsh.mw, tsh.path.high)
  let ft := { ft with g := { ft.g with t := default, pm := default }, sh := default }
  let fs := if ins.op matches .ret .. then { fs with frees := fs.frees + t.allocs.length } else fs
  let ⟨o, sh', ms, out⟩ := mstep c.env c.ops c.prog c.mp t pm tsh ms #[]
  let fs := fnextGoStepTrace ins o fs
  match (match o, pre with | .next .., some (ft0, ms0) => (taintCopy c ft0 ins ms0).map some | _, _ => .ok none) with
  | .error why => fail why ms fs
  | .ok cp =>
  let (sh', ms) := match cp with | some (ms, l) => ({ sh' with mw := max mw0 l }, ms) | none => (sh', ms)
  let fs := fnextGoStepStamp o mw sh'.mw fs
  let (o, sh', fs) := fnextGoStepOvf c ins nanPriv o sh' fs
  let (o, sh') := match c.dx, o with
    | some dx, .next t' pm a =>
      if ins.dst == 0 || !DiffExec.applies ins.op then (o, sh') else
      let s := DiffExec.untie dx ins t'.regs (shOf sh'.regs) (sh'.regs.getD ins.dst .exact)
      let (s, v?) := DiffExec.post dx ins t'.regs s t'.ctx t'.steps
      let sh' := { sh' with regs := sh'.regs.setIfInBounds ins.dst s }
      match v? with | some v => (.next { t' with regs := t'.regs.setIfInBounds ins.dst v } pm a, sh') | none => (o, sh')
    | _, _ => (o, sh')
  let isIndCall : Bool := match ins.op with | .ext name _ _ => name == "airlean.indirect_call" | _ => false
  let sh' := if c.ptrLines.isEmpty || ins.dst == 0 || isIndCall || !c.ptrLines.contains ins.line then sh' else
    { sh' with regs := sh'.regs.modify ins.dst fun s => s.map ptrSh }
  let (o, sh', ivs') := fnextGoUlp c ft ins high o sh'
  fnextGoPost c nextF go ft ins high o sh' ivs' ms fs out

def fnextGoBody (nextF go : FT → MemShs → Acc → Res) (ft : FT) (ms : MemShs) (fs : Acc) : Res :=
  let t := ft.g.t; let ins := insAt c t
  if (match ft.proof with | some p => !p.gated | none => false) then
    let p := ft.proof.getD default
    let p : Except String Proof :=
      if p.chk != 0 && !exactSh (ft.sh.regs.getD p.chk .exact) then .ok { p with result := some none }
      else (proofPre c t ft.sh.regs ins { p with chk := 0 }).map fun | some p => p | none => { p with result := some none }
    match p with
    | .error why => fail why ms fs
    | .ok p =>
      if p.result.isSome then
        let ft := { ft with proof := some p, g := { ft.g with t := { t with steps := p.steps0 } } }
        ⟨.fault .budget p.line ft, ms, fs, ft⟩
      else go { ft with proof := some { p with gated := true } } ms fs
  else
  if (match ins.op with | .ext name _ _ => Tensor.isTensor name | _ => false) then
    if ft.proof.isSome then fail s!"a tensor operation in the proof at line {ins.line}" ms fs else tensorGo c ft ins ms fs else
  let privMat? : Option (String × Ty × Array Opnd) := match ins.op with
    | .ext name ty as =>
      if name.startsWith "air.simdgroup_matrix" && (hasSub name "_load" || hasSub name "_store") &&
          !as.any (c.prog.shared ∘ fetch t.regs) then some (name, ty, as) else none
    | _ => none
  if let some (name, ty, as) := privMat? then fnextPrivMat c go ft ins name ty as ms fs else
  let nanPriv : Option Bool := match ins.op with
    | .load ty a _ => match c.home (fetch t.regs a) with
      | h@(.ptr _ q) =>
        if !nanLoad c.env.layout fs ty h || c.shared.contains q.alloc then some false else
        nanBits c.env.layout ty q.off.toNat fun o =>
          match c.ops.load ft.g.pm (.int 8) (.ptr 0 ⟨q.alloc, o⟩) none with | .ok (.int _ b) => some b.toUInt8 | _ => none
      | _ => some false
    | _ => some false
  if nanPriv.isNone then fail s!"load of NaN bits at line {ins.line}" ms fs else
  let mw := match ins.op with
    | .store _ _ a _ => if exactSh (shOf ft.sh.regs a) then 0 else 1
    | .condbr a .. | .switch a .. => if exactSh (shOf ft.sh.regs a) then 0 else 2
    | .ext name _ as =>
      if name == "airlean.indirect_call" && !exactSh (shOf ft.sh.regs (as.getD 0 (.const unset))) then 2
      else if (name.startsWith "llvm.memcpy" || name.startsWith "llvm.memmove") &&
          !(exactSh (shOf ft.sh.regs (as.getD 0 (.const unset))) && exactSh (shOf ft.sh.regs (as.getD 2 (.const unset)))) then 1 else 0
    | _ => 0
  let fs := if mw == 2 && !fs.syncTaint && ctlSyncAt c t then { fs with syncTaint := true } else fs
  let fs := if c.dx.isNone then fs else
    let dev := match c.mp.fns[t.fn]? with | some (some mf) => mf.devStores.getD (mf.blockOf.getD t.pc 0) true | _ => true
    { fs with dx := DiffExec.probe fs.dx ins (shOf ft.sh.regs) dev (t.depth == 0) }
  match texBranch c ft ins mw ms fs with
  | .error why => fail why ms fs
  | .ok (ms, fs) => fnextGoStep c nextF go ft ins nanPriv mw ms fs

def fnextGo (nextF go : FT → MemShs → Acc → Res) (ft : FT) (ms : MemShs) (fs : Acc) : Res :=
  let t := ft.g.t
  let fs := match fs.tr with
    | none => fs
    | some w =>
      let cur := w.isWit t.ctx.tg t.ctx.lid
      let w := match w.pend with
        | some (_, reg, n0) =>
          if !cur then w
          else if (fs.fs.extract n0 fs.fs.size).any (fun f => w.stops f.kind f.line f.tg f.lid && !lateUninit w f) then w.found true
          else w.commit (if reg == 0 then none else t.regs[reg]?)
        | none => w
      { fs with tr := some { w with cur, n0 := fs.fs.size } }
  fnextGoBody c nextF go ft ms fs

def fnextEntry (go : FT → MemShs → Acc → Res) (ft : FT) (ms : MemShs) (fs : Acc) : Res :=
  let (ft, ms, fs) := match ft.pendAt with | some p => (match p.got with | some w => atomicDone ft p w ms fs | none => (ft, ms, fs)) | none => (ft, ms, fs)
  if ft.g.spinning then ⟨lift ft (GroupEval.next (M := Mem) c.ops c.prog c.cd c.cap ft.g), ms, fs, ft⟩ else
  match ft.g.stage with
  | .run => go ft ms fs
  | .mload ety n line [] got =>
    match c.zero ety with
    | .ok z =>
      let got := got ++ Array.replicate (2 - got.size) z
      let v : Val := .vec (got ++ Array.replicate (n - got.size) (.undef ety))
      go { ft with g := GroupEval.resumed ft.g (some v) } ms fs
    | .error _ => fail "zero value" ms fs
  | _ => ⟨lift ft (GroupEval.next (M := Mem) c.ops c.prog c.cd c.cap ft.g), ms, fs, ft⟩

def fnextFuel : Nat → Bool → FT → MemShs → Acc → Res
  | 0, _, _, ms, fs => fail "fnext fuel exhausted" ms fs
  | fuel + 1, true, ft, ms, fs => fnextEntry c (fnextFuel fuel false) ft ms fs
  | fuel + 1, false, ft, ms, fs => fnextGo c (fnextFuel fuel true) (fnextFuel fuel false) ft ms fs

def fnext (ft : FT) (ms : MemShs) (fs : Acc) : Res :=
  fnextFuel c (2 * c.cap + 64 * maxEntries + 100000) true ft ms fs
end

/-! ## The run loop -/

/-- Inter-dispatch checker observations (`airlean/hazard/access.py`). -/
structure Hz where
  track : Std.HashMap Nat Nat := {}
  masks : Std.HashMap (Nat × Nat) ByteArray := {}
  seeded : Std.HashSet Nat := {}
  uses : Array Fnd := #[]
  log : Option (Array (Nat × Nat × Nat × Nat × UInt8)) := none
  deriving Inhabited

def devOvPage : Nat := 4096

/-- Per-threadgroup device memory overlay over read-only `Mem` (parallel TG mode). -/
structure DevOv where
  tgIds : Std.HashSet Nat := {}
  pages : Std.HashMap (Nat × Nat) (ByteArray × ByteArray) := {}
  reads : Array (Nat × Nat × Nat) := #[]
  writes : Array (Nat × Nat × Nat) := #[]
  spun : Bool := false
  deriving Inhabited

@[inline] def DevOv.pushRange (rs : Array (Nat × Nat × Nat)) (alloc off n : Nat) : Array (Nat × Nat × Nat) :=
  if n == 0 then rs else match rs.back? with
  | some (a, lo, len) =>
    if a == alloc && off ≤ lo + len && lo ≤ off + n then
      let lo' := min lo off
      rs.set! (rs.size - 1) (a, lo', max (lo + len) (off + n) - lo')
    else rs.push (alloc, off, n)
  | none => rs.push (alloc, off, n)

/-- State of a finder run across threadgroups. -/
structure Run where
  ms : MemShs
  found : Std.HashMap (String × Nat) Fnd := {}
  order : Array (String × Nat) := #[]
  races : Bool := true
  exitBeforeBarrier : Bool := true
  reportSuspect : Bool := true
  mw : Nat := 0
  nan : Std.HashSet Nat := {}
  rt : Bool := false
  wanted : Array (String × Nat) := #[]
  done : Bool := false
  mwLvl : UInt8 := 0
  awr : Std.HashMap (Nat × Nat × Nat) Awr := {}
  epoch : Nat := 0
  epDev : Nat := 0
  epTg : Nat := 0
  init : Bool := false
  rc : RaceDet.Cfg := {}
  rd : RaceDet.St := {}
  racy : Array RaceDet.Info := #[]
  tgIds : Std.HashSet Nat := {}
  pending : Array Fnd := #[]
  tgs : Nat := 0
  viewHolders : Std.HashSet Nat := {}
  ovf : Array String := #[]
  frees : Nat := 0
  emu64 : Std.HashMap (Nat × Nat) (Array (Dim3 × Dim3)) := {}
  oobw : Bool := false
  sparse : Std.HashMap Nat (Paged × Paged) := {}
  stopped : Option String := none
  tex : Texture.Dyn := {}
  hz : Hz := {}
  dx : DiffExec.Probe := {}
  tr : Option WitTrace := none
  pf : Option PerfFacts.St := none
  devOv : Option DevOv := none

def mwBudget : Nat := 2 ^ 28

def raceFnd (i : RaceDet.Info) (definite : Bool) : Fnd :=
  { kind := "race", line := i.line, tg := i.wit.1, lid := i.wit.2, other := some i.other, rule := i.rule, definite, race := some i }

def Run.unbenign (r : Run) (line : Nat) : Run :=
  match r.found.get? ("race", line) with
  | some g => if g.race.any (·.benign) then { r with found := r.found.erase ("race", line), order := r.order.filter (· != ("race", line)) } else r
  | none => r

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

def Run.add (r : Run) (f : Fnd) : Run :=
  match f.raceUse with
  | some (i, what, ul) =>
    if (r.found.get? ("race", f.line)).any (·.definite) then r else
    match r.racy[i]? with
    | some info => r.add1 { raceFnd { info with suffix := .use what f.useAlloc ul } (f.definite && f.note.isEmpty) with mw := f.mw }
    | none => r
  | none => r.add1 f

def Run.tgUninit (r : Run) (f : Fnd) : Bool :=
  f.kind == "uninit-read" && f.origin.any fun o => o.allocaLine.isNone && r.tgIds.contains o.alloc

def Run.traced (r : Run) (f : Fnd) (drop : Bool) : Run :=
  match r.tr with
  | some w => if w.stops f.kind f.line f.tg f.lid then { r with tr := some (w.found drop) } else r
  | none => r

def Run.addAll (r : Run) (fs : Array Fnd) (defer : Bool := true) (drop : Bool := true) : Except String Run :=
  let (uses, fs) := if r.hz.seeded.isEmpty then (#[], fs) else fs.partition fun f => f.kind == "uninit-read" && f.origin.any (r.hz.seeded.contains ·.alloc)
  let r := if uses.isEmpty then r else { r with hz := { r.hz with uses := r.hz.uses ++ uses } }
  let r := fs.foldl (fun r f => if defer && r.tgUninit f then { r with pending := r.pending.push f } else (r.add f).traced f drop) r
  .ok { r with done := !r.wanted.isEmpty && r.wanted.all (fun k => (r.found.get? k).any (·.definite)) || r.tr.any (·.hit) }

def Run.startTg (r : Run) (n : Nat) : Run :=
  { r with rd := r.rd.start r.tgs n, tgs := r.tgs + 1, pending := #[], epDev := 0, epTg := 0 }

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

def Run.unpark (r : Run) (p : TgPart) : Run :=
  let d := p.rd
  { r with epoch := p.epoch, epDev := p.epDev, epTg := p.epTg, pending := p.pending,
           ms := p.sh.foldl (fun ms (id, x) => ms.insert id x) r.ms,
           rd := { r.rd with tgm := d.tgm, tg := d.tg, epoch := d.epoch, phase := d.phase, fired := d.fired,
                             raced := d.raced, ww := d.ww, wwAt := d.wwAt, syncTaintTg := d.syncTaintTg,
                             hb := d.hb, mep1 := d.mep1, mep3 := d.mep3 } }

def Run.flush (r : Run) : Except String Run := do
  let (rd, outs) ← RaceDet.St.flushWW r.rc r.rd
  { r with rd }.addAll (outs.map fun (o : RaceDet.Out) => raceFnd o.info o.definite) (drop := false)

def Run.finalize (r : Run) : Except String Run :=
  let keep := r.pending.filter fun f => match f.origin with
    | some o => !(0 ≤ o.off && r.rd.hit o.alloc o.off.toNat o.bytes) | none => true
  { r with pending := #[] }.addAll (keep.map fun (f : Fnd) => { f with mw := none }) (defer := false) (drop := false)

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
      -- Take masks out of `r` for RC=1 in-place updates.
      let (hz, r) := (r.hz, { r with hz := {} })
      let (ms, hz) := (hz.masks, { hz with masks := {} })
      let m := (ms.get? key).getD (Shadow.fillBytes 0 size)
      let ms := ms.erase key
      let m := Shadow.setBytes m l.off (l.off + n) 0xFF bit
      { r with hz := { hz with masks := ms.insert key m } }

@[inline] def Run.pfRec (r : Run) (s : FT) (l : Loc) (n : Nat) (write atomic trk : Bool) (line : Nat) : Run :=
  match r.pf with
  | some pf =>
    if atomic || n == 0 || r.init || !trk || !(l.space == 1 || l.space == 3) then r else
    let r := { r with pf := none }
    let ctx := s.g.t.ctx
    let lin := ctx.tg.x + ctx.tgs.x * (ctx.tg.y + ctx.tgs.y * ctx.tg.z)
    let w := ctx.simdWidth
    { r with pf := some (pf.record lin (ctx.tidx / w) r.epoch line (ctx.tidx % w) write
                           { space := l.space, alloc := l.alloc, off := l.off, n, taint := s.rtaint }) }
  | none => r

def taintSuspect (s : FT) (elem : Option Nat) (d : Nat) (whole sh : Shd) (flag : Bool) : FT :=
  if !flag then s else
  let sh' := sh.approx
  let sh' := match elem, whole with | some k, .many xs => .many (xs.setIfInBounds k sh') | _, _ => sh'
  { s with sh := { s.sh with regs := s.sh.regs.setIfInBounds d sh' } }

def Run.access (r : Run) (j : Nat) (s : FT) (l : Loc) (n : Nat) (write atomic : Bool) (line : Nat)
    (m : Mem) : Except String (Run × FT) := do
  let r := r.hzRec l n write atomic s.rtaint
  if s.quiet then return (r, { s with quiet := false, via := none })
  let via := s.via.filter fun (_, h, _) => h == l.alloc
  let s := { s with via := none }
  let trk := if atomic then r.rc.trkW.contains l.alloc || r.rc.trkR.contains l.alloc
    else if write then r.rc.trkW.contains l.alloc else r.rc.trkR.contains l.alloc
  let r := r.pfRec s l n write atomic trk line
  if !r.races || n == 0 || l.space > 3 || !trk || (l.space == 2 && r.viewHolders.contains l.alloc) then return (r, s)
  let ctx := s.g.t.ctx
  let elem : Option Nat := match s.g.stage with
    | .mload _ _ _ _ got => if write || atomic then none else some got.size | _ => none
  let plain := !write && !atomic && (s.plain || elem.isSome)
  let scope : Nat := if atomic then match s.pendAt with | some p => if p.sem.2.2.2 then 2 else p.sem.2.1 | none => 2 else 2
  let a : RaceDet.Access := { th := j, wit := (ctx.tg, ctx.lid), write, atomic, line, taint := s.rtaint, plain,
                              view := via.map fun (v, _, at_) => (v, at_), off := l.off, size := n, scope }
  let data := ((m.get? l.alloc).map (·.data)).getD .empty
  let sp := r.sparse.get? l.alloc
  let byte (i : Nat) : UInt8 := match sp with
    | some (d, _) => d.get i
    | none => match r.devOv with
      | some ov => match ov.pages.get? (l.alloc, i / devOvPage) with
        | some (dp, _) => dp[i % devOvPage]?.getD 0 | none => data[i]?.getD 0
      | none => data[i]?.getD 0
  let snapOf (w : Nat) : UInt32 :=
    let base := w * 4
    (byte base).toUInt32 ||| ((byte (base + 1)).toUInt32 <<< 8) ||| ((byte (base + 2)).toUInt32 <<< 16) ||| ((byte (base + 3)).toUInt32 <<< 24)
  -- Take `rd` out of `r` for RC=1 in-place updates.
  let rd0 := r.rd; let r := { r with rd := {} }
  let (rd, outs) ← RaceDet.access r.rc rd0 a l.space l.alloc l.off n snapOf
  if !atomic && !outs.isEmpty && (s.pendAt.isSome || s.g.stage matches .back .. || s.g.stage matches .backF ..) then
    throw s!"a race on a compare-exchange's expected value at line {line}"
  if s.tens && !outs.isEmpty then throw s!"a race on a tensor operation's access at line {line}"
  let mut r := { r with rd }
  let mut racy : Option Nat := none
  let d := s.g.t.pending
  let whole := s.sh.regs.getD d .exact
  let sh := match elem with | some k => whole.get k | none => whole
  for o in outs do
    if o.deferrable && o.definite && sh.summary.bad.isNone then
      let f := if (r.found.get? ("race", line)).any (·.definite) then raceFnd o.info true else raceFnd { o.info with suffix := .unused } false
      r ← r.addAll #[f]
      if racy.isNone then racy := some r.racy.size; r := { r with racy := r.racy.push o.info }
    else r ← r.addAll #[raceFnd o.info o.definite]
  match racy with
  | some i =>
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

def Run.sparseAccess (r : Run) (l : Loc) (n : Nat) (bs : Option ByteArray) : Except String (Run × ByteArray) :=
  let (sp, r) := (r.sparse, { r with sparse := {} })
  let (d, s) := sp.getD l.alloc default
  let sp := sp.erase l.alloc
  let ms := r.ms.modify l.alloc fun (c, a) => (c.setRange l.off (l.off + n) 0xFF 0, a)
  let over := match ms.get? l.alloc with | some (c, _) => c.pg.any (·.over) | none => true
  if over = true then .error "buffer too large: the pages of a sparse buffer it touches" else
  if l.off + n > d.size then .error "sparse buffer access out of bounds" else
  let (d, s) := (Sparse.touch d l.off n, Sparse.touch s l.off n)
  match bs with
  | none => .ok ({ r with ms, sparse := sp.insert l.alloc (d, s) }, Sparse.load d s l.off n)
  | some bs =>
    let (d, s) := Sparse.store d s l.off bs (4 ≤ l.space)
    .ok ({ r with ms, sparse := sp.insert l.alloc (d, s) }, .empty)

def Run.recordDevRead (r : Run) (m : Mem) (alloc lo hi : Nat) : Run :=
  match r.devOv with
  | some ov =>
    if ov.tgIds.contains alloc then r else
    let sz := ((m.get? alloc).map (·.data.size)).getD 0
    let hi' := min hi sz
    if lo < hi' then
      let r0 := { r with devOv := none }
      let ⟨tgIds, pages, reads, writes, spun⟩ := ov
      { r0 with devOv := some ⟨tgIds, pages, DevOv.pushRange reads alloc lo (hi' - lo), writes, spun⟩ }
    else r
  | none => r

@[inline] private def devPlainSlice (a : Alloc) (o n : Nat) : ByteArray :=
  let d := a.data.extract o (o + n)
  if Concrete.allInit a.state o n then d else d ++ a.state.extract o (o + n)

def Run.memLoad (r : Run) (m : Mem) (l : Loc) (n : Nat) (why : Fault → String) : Except String (Run × ByteArray) :=
  if r.sparse.contains l.alloc then r.sparseAccess l n none
  else match r.devOv with
  | some ov =>
    if ov.tgIds.contains l.alloc then
      match Concrete.bytes.load m l n with | .ok bs => .ok (r, bs) | .error f => .error (why f)
    else match m.access ⟨l.alloc, l.off⟩ n false with
      | .error f => .error (why f)
      | .ok (k, o) =>
        let r0 := { r with devOv := none }
        let ⟨tgIds, pages, reads, writes, spun⟩ := ov
        let reads := DevOv.pushRange reads l.alloc o n
        let a := m.allocs[k]!
        if n == 0 || pages.isEmpty then .ok ({ r0 with devOv := some ⟨tgIds, pages, reads, writes, spun⟩ }, devPlainSlice a o n)
        else
          let p0 := o / devOvPage; let p1 := (o + n - 1) / devOvPage
          let hasOv := Id.run do
            for p in [p0 : p1 + 1] do if pages.contains (l.alloc, p) then return true
            return false
          let bs := if !hasOv then devPlainSlice a o n else Id.run do
              let mut (d, s, initAll) := (ByteArray.emptyWithCapacity n, ByteArray.emptyWithCapacity n, true)
              for p in [p0 : p1 + 1] do
                let pLo := p * devOvPage; let segLo := max o pLo; let len := min (o + n) (pLo + devOvPage) - segLo
                let (dp, sp, off0) := match pages.get? (l.alloc, p) with | some (dp, sp) => (dp, sp, segLo - pLo) | none => (a.data, a.state, segLo)
                d := d ++ dp.extract off0 (off0 + len)
                if initAll && !Concrete.allInit sp off0 len then initAll := false
                s := s ++ sp.extract off0 (off0 + len)
              return if initAll then d else d ++ s
          .ok ({ r0 with devOv := some ⟨tgIds, pages, reads, writes, spun⟩ }, bs)
  | none => match Concrete.bytes.load m l n with | .ok bs => .ok (r, bs) | .error f => .error (why f)

def Run.memStore (r : Run) (m : Mem) (l : Loc) (bs : ByteArray) (why : Fault → String) : Except String (Run × Mem) :=
  if r.sparse.contains l.alloc then (fun (r, _) => (r, m)) <$> r.sparseAccess l bs.size (some bs)
  else match r.devOv with
  | some ov =>
    if ov.tgIds.contains l.alloc then
      match Concrete.bytes.store m l bs with | .ok m => .ok (r, m) | .error f => .error (why f)
    else match m.access ⟨l.alloc, l.off⟩ bs.size true with
      | .error f => .error (why f)
      | .ok (k, o) =>
        if bs.size == 0 then .ok (r, m) else
        let a := m.allocs[k]!; let r0 := { r with devOv := none }
        let ⟨tgIds, pages, reads, writes, spun⟩ := ov
        let writes := DevOv.pushRange writes l.alloc o bs.size
        let pages := Id.run do
          let mut pages := pages
          for p in [o / devOvPage : (o + bs.size - 1) / devOvPage + 1] do
            let pLo := p * devOvPage; let pHi := min (pLo + devOvPage) a.data.size
            let segLo := max o pLo; let len := min (o + bs.size) pHi - segLo
            let (dstOff, srcOff) := (segLo - pLo, segLo - o)
            let (dp, sp) := match pages.get? (l.alloc, p) with | some pair => pair | none => (a.data.extract pLo pHi, a.state.extract pLo pHi)
            pages := pages.erase (l.alloc, p)
            let (dp, sp) := if 4 ≤ l.space then (dp, bs.copySlice srcOff sp dstOff len) else (bs.copySlice srcOff dp dstOff len, fill sp dstOff stInit len)
            pages := pages.insert (l.alloc, p) (dp, sp)
          return pages
        .ok ({ r0 with devOv := some ⟨tgIds, pages, reads, writes, spun⟩ }, m)
  | none => match Concrete.bytes.store m l bs with | .ok m => .ok (r, m) | .error f => .error (why f)

section
variable (c : Cfg)

structure TS where
  fts : Std.HashMap Nat FT
  r : Run
  mem : Mem
  acc : Acc

def tlift {α : Type} : Except String α → Tensor.TM TS α
  | .ok a => pure a | .error w => throw (.fallback w)

def sharedAt (q : Ptr) : Val :=
  .ptr (match (c.shared.get? q.alloc).map (·.space) with | some 0 | none => 1 | some sp => sp) q

def privOf (ft : FT) (q : Ptr) : Bool :=
  ft.g.pm.base ≤ q.alloc && q.alloc < ft.g.pm.base + Concrete.privMax

@[inline] def tportStores (j line : Nat) (ft : FT) : List (Loc × ByteArray) → TS → Tensor.TM TS TS
  | [], s => pure s
  | (l, bs) :: rest, s => do
    let (r, m) ← tlift (s.r.memStore s.mem l bs faultText)
    let (r, ft') ← tlift (r.access j (s.fts.getD j ft) l bs.size true false line m)
    tportStores j line ft rest { s with mem := m, r, fts := s.fts.insert j ft' }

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
        | .ok v => pure v | .error f => Tensor.fb s!"a tensor access of thread memory at line {line}: {faultText f}"
      let (some lt, some (cell, _)) := (ltree c.env.layout 64 ty 0, s.r.ms.get? q.alloc)
        | Tensor.fb s!"a tensor access of thread memory at line {line}"
      let sh := (loadSh cell q.alloc q.off.toNat line lt).summary
      if sh.bad.isSome then Tensor.fb s!"a poison-like tensor element at line {line}"
      if !s.acc.rt then set { s with acc := { s.acc with rt := readsTainted s.r.ms q.alloc q.off n } }
      pure (v, sh)
    else
      let k := s.acc.fs.size; let p := sharedAt c q
      let (ft, acc, shd, l?) ← tlift (elemLoad c ft sp ty p line s.r.ms s.acc)
      if (acc.fs.extract k acc.fs.size).any (·.rule == "misaligned") then Tensor.fb s!"a misaligned tensor access at line {line}"
      let sh := shd.summary
      if sh.bad.isSome then Tensor.fb s!"a poison-like tensor element at line {line}"
      match l? with
      | none => set { s with acc, fts := s.fts.insert j ft }; pure (← tlift ((c.zero ty).mapError faultText), sh)
      | some l =>
        let (r, bs) ← tlift (s.r.memLoad s.mem l n faultText)
        let v ← tlift ((c.cd.dec ty bs).mapError faultText)
        let (r, ft) ← tlift (r.access j ft l n false false line s.mem)
        set { s with acc, r, fts := s.fts.insert j ft }; pure (v, sh)
  st j line p sp ty v sv := do
    let s ← get
    let some ft := s.fts.get? j | Tensor.fb "a tensor operation's thread"
    let .ptr _ q := p | Tensor.fb s!"a tensor address at line {line}"
    if Tensor.isSet sp then Tensor.fb s!"a tensor store through an inexact address at line {line}"
    if privOf ft q then
      let pm ← match c.ops.store ft.g.pm ty v (.ptr 0 q) none with
        | .ok pm => pure pm | .error f => Tensor.fb s!"a tensor access of thread memory at line {line}: {faultText f}"
      let (some lt, some _) := (ltree c.env.layout 64 ty 0, s.r.ms.get? q.alloc)
        | Tensor.fb s!"a tensor access of thread memory at line {line}"
      let r := s.r; let ms := r.ms; let s := { s with r := { r with ms := {} } }
      let ms := ms.modify q.alloc fun (cell, sp') => (storeSh (writeSh ft.sh.path (.one sv)) q.off.toNat cell lt, sp')
      set { s with fts := s.fts.insert j { ft with g := { ft.g with pm } }, r := { s.r with ms }, acc := nanStore s.acc v p }
    else
      let k := s.acc.fs.size; let p := sharedAt c q
      let (ms, acc, ss?) ← tlift (elemStore c ft sp (.const unset) ty v (.one sv) p line s.r.ms s.acc)
      if (acc.fs.extract k acc.fs.size).any (·.rule == "misaligned") then Tensor.fb s!"a misaligned tensor access at line {line}"
      set (← tportStores j line ft (ss?.getD []) { s with r := { s.r with ms }, acc })
  edge j line what := do
    let s ← get
    let ctx := ((s.fts.get? j).map (·.g.t.ctx)).getD default
    let f : Fnd := { kind := "oob-write", line, tg := ctx.tg, lid := ctx.lid, rule := "", definite := false, note := what }
    set { s with acc := { s.acc with fs := s.acc.fs.push f } }

def tstate (st : GSt) (r : Run) (fts : Std.HashMap Nat FT) : TS :=
  { fts, r, mem := st.mem,
    acc := { nan := r.nan, rt := r.rt, lvl := r.mwLvl, awr := r.awr, ovf := r.ovf, frees := r.frees,
             emu64 := r.emu64, oobw := r.oobw, tex := r.tex, lin := if r.init then 0 else st.tg + 1,
             epoch := r.epoch, epDev := r.epDev, epTg := r.epTg } }

def tdone (ts : TS) (stop : Option String) : Except String Run := do
  let acc := ts.acc.stamp 0
  if acc.mw != 0 then throw "a tensor operation's write through an inexact address"
  let r := { ts.r with nan := acc.nan, rt := ts.r.rt || acc.rt, mwLvl := acc.lvl, awr := acc.awr,
                       ovf := acc.ovf, frees := acc.frees, emu64 := acc.emu64, oobw := acc.oobw, tex := acc.tex }
  let r ← r.addAll acc.fs
  pure (match stop with | some w => { r with stopped := some ("tensor operation: " ++ w), done := true } | none => r)

def tpast (ft : FT) (v : Option (Val × Sh)) (step : Bool := true) : FT :=
  let ft := skip ft (insAt c ft.g.t) (v.map (·.1)) (.one ((v.map (·.2)).getD {}))
  { ft with tens := false, g := { ft.g with t := { ft.g.t with steps := ft.g.t.steps + (if step then 1 else 0) } } }

def unseg (ft : FT) : FT := { ft with g := { ft.g with t := { ft.g.t with steps := ft.seg } } }

def targs (ft : FT) : Array Val × Array Sh × Ty × String :=
  match (insAt c ft.g.t).op with
  | .ext name rty as => (as.map (fetch ft.g.t.regs), as.map fun o => (shOf ft.sh.regs o).summary, rty, name)
  | _ => (#[], #[], .void, "")

def tensorStep (st : GSt) (r : Run) (j : Nat) (s : FT) : Except String (FT × GSt × Run) := do
  let (args, shs, rty, name) := targs c s; let ctx := s.g.t.ctx
  let call : Tensor.Call := { name, args, shs, rty, lane := ctx.tidx % Tensor.SIMD, tidx := ctx.tidx, line := (insAt c s.g.t).line }
  match (Tensor.anyCall (tport c) j call).run (tstate st r (({} : Std.HashMap Nat FT).insert j s)) with
  | .ok v ts => pure (tpast c (ts.fts.getD j s) v, { st with mem := ts.mem }, ← tdone ts none)
  | .error (.fallback w) _ => throw w
  | .error (.stop w) ts => pure (unseg (ts.fts.getD j s), { st with mem := ts.mem }, ← tdone ts (some w))

def wholeRun (s : FT) : Bool :=
  let (args, _, _, name) := targs c s
  name.startsWith (Tensor.CONV ++ "run_") || !(Tensor.runScopeArg? name args matches some (.int _ 32))

def tensorUniform (st : GSt) (r : Run) (js scope : List Nat) (site : Nat) : Except String (Option Run) := do
  let out := scope.filter (!js.contains ·)
  if out.isEmpty then return none
  let away := out.filter (!st.ths[·]!.isDone)
  if away.any (st.ths[·]! matches .spin ..) then
    return some { r with stopped := some s!"tensor operation: run while a thread of its scope spin-waits (line {site})", done := true }
  if scope.any (st.ths[·]!.state.sh.path.high) then throw s!"a tensor run at line {site} entered by part of its scope on a tainted path"
  let o := (away ++ out).head!
  let wl := match st.ths[o]! with | .coll l .. | .barrier l .. => l | _ => 0
  let (t0, to) := (st.ths[js.head!]!.state.g.t.ctx, st.ths[o]!.state.g.t.ctx)
  let f : Fnd := { kind := "barrier-divergence", line := site, tg := t0.tg, lid := t0.lid, other := some (to.tg, to.lid),
                   rule := "tensor-op-uniform", definite := !away.isEmpty,
                   sizes := [js.length, scope.length, out.length - away.length, if away.isEmpty then 0 else wl] }
  let r ← r.addAll #[f]
  return some { r with stopped := some s!"tensor operation: run entered by part of its execution scope (line {site})", done := true }

@[inline] def tensorRunPost (st : GSt) (js : List Nat) : EStateM.Result Tensor.Err TS Unit → Except String (GSt × Run)
  | .error (.fallback w) _ => throw w
  | .error (.stop w) ts => do return ({ st with mem := ts.mem }, ← tdone ts (some w))
  | .ok () ts => do
    let mut r' ← tdone ts none
    let mut ths := st.ths
    for j in js do ths := ths.set! j (lazyNext { tpast c (ts.fts.getD j default) none false with lazy := true })
    for g in (js.map (· / SIMD)).eraseDups do
      let mask := js.foldl (fun (m : UInt32) j => if j / SIMD == g then m ||| (1 <<< (j % SIMD).toUInt32) else m) 0
      r' := { r' with rd := r'.rd.collective g mask }
    return ({ st with ths, mem := ts.mem, cur := 0 }, r')

def tensorRun (st : GSt) (r : Run) (js : List Nat) (site : Nat) : Except String (GSt × Run) := do
  let fts := js.foldl (fun m j => m.insert j st.ths[j]!.state) ({} : Std.HashMap Nat FT)
  let ls := js.toArray.map fun j =>
    let s := st.ths[j]!.state; let (args, shs, _, _) := targs c s
    ({ j, lane := s.g.t.ctx.tidx % SIMD, tidx := s.g.t.ctx.tidx, args, shs } : Tensor.Lane)
  let (_, _, _, name) := targs c st.ths[js.head!]!.state
  let nargs := ls[0]!.args.size
  let run : Tensor.TM TS Unit ← match Tensor.convRun? name nargs, Tensor.runSlots name nargs with
    | some (ta, tw, td, coop), _ => pure (Tensor.runConv (tport c) ta tw td coop site ls)
    | none, some (ops, slots, v2) => pure (Tensor.runMatmul (tport c) ops slots v2 site ls)
    | none, none => throw s!"tensor run {name}"
  tensorRunPost c st js (run.run (tstate st r fts))

def tensorFire (st : GSt) (r : Run) : Except String (Option (GSt × Run)) := do
  let n := st.ths.size
  let colls := (List.range n).filter (st.ths[·]!.isColl)
  let whole := colls.filter fun j => st.ths[j]!.state.tens && wholeRun c st.ths[j]!.state
  if !whole.isEmpty then
    if whole.length != colls.length then throw "a threadgroup tensor run while SIMD-group collectives wait"
    let prio (j : Nat) : Nat × Nat := match st.ths[j]! with | .coll site p .. => (p, site) | _ => (0, 0)
    let first := whole.foldl (fun b j => if (prio j).1 < (prio b).1 then j else b) whole.head!
    let site := (prio first).2
    let js := whole.filter fun j => (prio j).2 == site
    if let some r ← tensorUniform st r js (List.range n) site then return some (st, r)
    return some (← tensorRun c st r js site)
  let mut (st, r, any, other) := (st, r, false, false)
  for g in [0:(n + SIMD - 1) / SIMD] do
    let lanes := sgLanes n g
    let some site := bestSite st.ths lanes | continue
    let js := (collLanes st.ths lanes site).map (·.1)
    if !js.all (st.ths[·]!.state.tens) then other := true; continue
    if other then throw "a tensor run and another collective fire in one round"
    any := true
    if let some r' ← tensorUniform st r js lanes site then return some (st, r')
    (st, r) ← tensorRun c st r js site
    if r.done then return some (st, r)
  return if any then some (st, r) else none

@[inline] def actRunPost (j : Nat) (st : GSt) (r : Run) (res : Res) : Except String (GSt × Run) := do
  let acc := res.acc.stamp 0
  let r := { r with ms := res.ms, nan := acc.nan, rt := r.rt || acc.rt, mwLvl := acc.lvl, awr := acc.awr, ovf := acc.ovf, frees := acc.frees, emu64 := acc.emu64, tex := acc.tex, dx := acc.dx, tr := acc.tr, mw := r.mw + res.acc.mw * (if res.acc.mw == 0 then 0 else
    res.ms.fold (fun n _ (x : MemSh × AddrSpace) => if x.2 == 2 then n else n + x.1.size) 0) }
  let r := if acc.syncTaint then
      { r with rd := { r.rd with syncTaintTg := r.rd.syncTaintTg || acc.syncTaint,
                                 syncTaintDev := r.rd.syncTaintDev || (r.rc.usesAtomics && acc.syncTaint) } }
    else r
  return ({ st with ths := st.ths.set! j res.y }, ← r.addAll acc.fs)

@[inline] def actRun (j : Nat) (s : FT) (st : GSt) (r : Run) : Except String (GSt × Run) :=
  -- Take `ms` out of `r` for RC=1 in-place updates while the thread runs.
  let ms := r.ms; let r := { r with ms := {} }
  let acc0 : Acc := { nan := r.nan, rt := r.rt, lvl := r.mwLvl, awr := r.awr, ovf := r.ovf, frees := r.frees, emu64 := r.emu64, oobw := r.oobw, tex := r.tex, dx := r.dx,
                      lin := if r.init then 0 else st.tg + 1, epoch := r.epoch, epDev := r.epDev, epTg := r.epTg, tr := r.tr.map (·.segment) }
  actRunPost j st r (fnext c { s with lazy := false } ms acc0)

def act (st : GSt) (r : Run) (j : Nat) : Except String (GSt × Run) := do
  let run := actRun c j
  let load (r : Run) (m : Mem) (l : Loc) (n : Nat) (why : String) := r.memLoad m l n fun _ => why
  let store (r : Run) (m : Mem) (l : Loc) (bs : ByteArray) (why : String) := r.memStore m l bs fun _ => why
  let th := st.ths[j]!; let st := { st with ths := st.ths.set! j default }
  match th with
  | .fence _ _ _ s =>
    if s.tens then
      let (s, st, r) ← tensorStep c st r j s
      if r.done then return ({ st with ths := st.ths.set! j (.done s) }, r)
      run s { st with cur := j } r
    else
    let r := match s.fence with | some sem => { r with rd := r.rd.syncFence j sem } | none => r
    run { s with fence := none } { st with cur := j } r
  | .load l n line s k =>
    let (r, bs) ← load r st.mem l n "shared load fault"
    let (r, s) ← match s.nanLd with
      | none => pure (r, s)
      | some ty =>
        let r := r.recordDevRead st.mem l.alloc (l.off - 3) (l.off + n + 3)
        let s := { s with nanLd := none }
        match nanBits c.env.layout ty l.off fun o => match load r st.mem { l with off := o } 1 "" with | .ok (_, b) => b[0]? | .error _ => none with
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
    let some p := s.pendAt | .error "an atomic without its operands"
    let kind : RaceDet.AKind := match upd old with | none => .load | some _ => if p.storeOnly then .store else .rmw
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
      return ({ st with ths := st.ths.set! j (.done (unseg s)) }, { r with stopped := some (w.drop stopMark.length).toString, done := true })
    .error w
  | .fault f line _ => .error s!"fault at line {line}: {faultText f}"
  | _ => .error "finder: bad choice"

def barrierCheck (st : GSt) (r : Run) : Except String Run := do
  let ths := st.ths
  let waiting := (List.range ths.size).filter fun j => ths[j]!.isBar
  let site (j : Nat) : Nat × Nat := match ths[j]! with | .barrier s p _ _ => (s, p) | _ => (0, 0)
  let sites := waiting.foldl (fun acc j => if acc.any (·.1 == (site j).1) then acc else acc ++ [site j]) []
  let mut r := r
  if sites.length > 1 then
    let tainted := waiting.any fun j => match ths[j]! with | .barrier _ _ _ s => s.barTaint | _ => false
    let groups := sites.mergeSort fun a b => a.2 ≤ b.2
    let first (s : Nat) := (waiting.find? fun j => (site j).1 == s).getD 0
    let size (s : Nat) := (waiting.filter fun j => (site j).1 == s).length
    match groups with
    | g0 :: g1 :: _ =>
      let t0 := ths[first g0.1]!.state.g.t.ctx; let t1 := ths[first g1.1]!.state.g.t.ctx
      let f : Fnd := { kind := "barrier-divergence", line := g1.1, tg := t1.tg, lid := t1.lid, other := some (t0.tg, t0.lid),
                       rule := "barrier-divergence", lines := (sites.map (·.1)).mergeSort (· ≤ ·),
                       sizes := [size g0.1, size g1.1, groups.length, g0.1], definite := !tainted }
      r ← r.addAll #[f] (drop := false)
    | _ => pure ()
  let gone := (List.range ths.size).filter fun j => ths[j]!.isDone
  match r.exitBeforeBarrier, gone.head?, waiting.head? with
  | true, some g, some w =>
    let tw := ths[w]!.state.g.t.ctx; let tg := ths[g]!.state.g.t.ctx
    let f : Fnd := { kind := "barrier-divergence", line := (site w).1, tg := tw.tg, lid := tw.lid,
                     other := some (tg.tg, tg.lid), rule := "", definite := false, sizes := [gone.length, waiting.length] }
    r ← r.addAll #[f] (drop := false)
  | _, _, _ => pure ()
  return r

/-- One SIMD group's `simdgroup_barrier` arrival check. -/
def simdBarCheckOne (ths : Array (Group.Yield FT Mem)) (r : Run) (g : Nat) : Except String Run :=
  let lanes := Group.sgLanes ths.size g
  let syncs := lanes.filter fun j => match ths[j]! with
    | .coll _ _ c args s _ =>
      (match c.kind with | .sync => true | _ => false) && !Group.isMatSyncColl c args &&
        !s.tens && !s.g.matSync && !(s.g.stage matches .matSync ..)
    | _ => false
  if syncs.isEmpty then pure r
  else
    let tainted := lanes.any fun j => let s := ths[j]!.state; s.barTaint || s.sh.path.high
    let collSites := lanes.foldl (fun (acc : List Nat) j => match ths[j]! with
      | .coll s _ _ _ _ _ => if acc.contains s then acc else acc ++ [s] | _ => acc) []
    let other := lanes.find? fun j => match ths[j]! with | .done _ | .barrier .. => true | _ => false
    let firstSync := syncs[0]!
    let syncSite := match ths[firstSync]! with | .coll s _ _ _ _ _ => s | _ => 0
    if collSites.length > 1 then
      let otherLane := (lanes.find? fun j => match ths[j]! with | .coll s _ _ _ _ _ => s != syncSite | _ => false).getD firstSync
      let t1 := ths[firstSync]!.state.g.t.ctx; let t0 := ths[otherLane]!.state.g.t.ctx
      let f : Fnd := { kind := "barrier-divergence", line := syncSite, tg := t1.tg, lid := t1.lid, other := some (t0.tg, t0.lid),
                       rule := "simdgroup-barrier-divergence", definite := !tainted, lines := collSites.mergeSort (· ≤ ·),
                       sizes := [syncs.length, lanes.length, 1], note := "simdgroup_barrier divergence within SIMD group" }
      r.addAll #[f] (drop := false)
    else if let some oj := other then
      let otherBar := lanes.any fun j => match ths[j]! with | .barrier .. => true | _ => false
      let t1 := ths[firstSync]!.state.g.t.ctx; let t0 := ths[oj]!.state.g.t.ctx
      let f : Fnd := { kind := "barrier-divergence", line := syncSite, tg := t1.tg, lid := t1.lid, other := some (t0.tg, t0.lid),
                       rule := "simdgroup-barrier-divergence", definite := otherBar && !tainted,
                       sizes := [syncs.length, lanes.length, 2], note := "partial SIMD-group arrival at simdgroup_barrier" }
      r.addAll #[f] (drop := false)
    else pure r

def simdBarCheck (st : GSt) (r : Run) : Except String Run :=
  (List.range ((st.ths.size + SIMD - 1) / SIMD)).foldlM (simdBarCheckOne st.ths) r

def fireColl (st : GSt) : Except (Group.Stopped FT Mem) GSt := do
  let mut st := st
  for g in [0:(st.ths.size + SIMD - 1) / SIMD] do
    let lanes := Group.sgLanes st.ths.size g
    let some site := Group.bestSite st.ths lanes | continue
    let cs := Group.collLanes st.ths lanes site
    let dsts : Array (Nat × Nat × Shd) := match cs.head? with
      | none => #[]
      | some (_, c, args) =>
        if c.kind matches .sync then #[] else
        let ids := if CollSh.moves c.kind then (CollSh.srcIds cs).toOption.getD #[] else #[]
        let vlen := match (args[if c.kind matches .mma _ then 2 else 0]? : Option Val) with | some (.vec es) => some es.size | _ => none
        let act := cs.foldl (fun a (j, _, _) => let s := st.ths[j]!.state; a.set! (j % SIMD) (some (s.collIn, s.sh.path.high))) (Array.replicate SIMD none)
        let shs := CollSh.collShs c site vlen act ids
        cs.foldl (fun a (j, _, _) => a.push (j, st.ths[j]!.state.g.t.pending, shs.getD (j % SIMD) .exact)) #[]
    st ← Group.fireSg lazyNext st g
    let mut ths := st.ths; st := { st with ths := #[] }
    for (j, d, x) in dsts do
      if d == 0 then continue
      let s := ths[j]!.state; ths := ths.set! j default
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

def collMasks (st : GSt) : Array UInt32 := Id.run do
  let n := st.ths.size
  let mut out := Array.mkEmpty ((n + SIMD - 1) / SIMD)
  for g in [0:(n + SIMD - 1) / SIMD] do
    let mut m : UInt32 := 0
    for i in [0:SIMD] do
      let k := g * SIMD + i
      if k < n then
        match st.ths[k]! with
        | .coll _ _ c args _ _ =>
          if !Group.isMatSyncColl c args then m := m ||| (1 <<< i.toUInt32)
        | _ => pure ()
    out := out.push m
  return out

def fired (before : Array UInt32) (st' : GSt) (rd : RaceDet.St) : RaceDet.St := Id.run do
  let mut rd := rd
  for g in [0:before.size] do
    let b := before[g]!
    if b == 0 then continue
    let lanes := (List.range SIMD).foldl (fun (m : UInt32) i =>
      let k := g * SIMD + i
      if (b >>> i.toUInt32) &&& 1 == 1 && !st'.ths[k]!.isColl then m ||| (1 <<< i.toUInt32) else m) 0
    if lanes != 0 then rd := rd.collective g lanes
  return rd

inductive TgEnd where
  | done | parked | stuck (j : Nat) | budget (j : Nat) (p : Proof)

inductive TgStep where
  | cont (st : GSt) (r : Run) | stop (st : GSt) (r : Run) (e : TgEnd)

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
    for y in st.ths do
      if let some l := y.state.g.uninit.find? (!y.state.seen.contains ·) then
        throw s!"uninitialised read at line {l} the monitor did not see"
    return .stop st (← (← r.flush).finalize) .done
  else
    let r ← barrierCheck st r
    if r.done then return .stop st r .done
    let r ← r.flush
    let fl (y : Group.Yield FT Mem) : Nat := match y with | .barrier _ _ f _ => f | _ => 0
    let waiting := (List.range st.ths.size).filter fun j => st.ths[j]!.isBar
    let flags := (waiting.head?.map fun j => fl st.ths[j]!).getD 0
    let all := waiting.foldl (fun a j => a &&& fl st.ths[j]!) flags
    let rd := r.rd.barrier flags r.rc.usesAtomics waiting all r.rc.strict
    match Group.fireBarrier lazyNext st with
    | .ok st => return .cont st { r with epoch := r.epoch + 1, epDev := r.epDev + (if all &&& 1 != 0 then 1 else 0),
                                         epTg := r.epTg + (if all &&& 2 != 0 then 1 else 0), rd,
                                         tex := if all &&& 4 != 0 then r.tex.clearRaces else r.tex }
    | .error (.fault _ _ _ (.unsupported w), _) => throw w
    | .error (e, _) => throw s!"barrier: {repr e}"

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
    if let some ov := r.devOv then
      if st.ths.any fun | .spin l .. => !ov.tgIds.contains l.alloc | _ => false then
        return .stop st { r with devOv := some { ov with spun := true } } .parked
    if let some st := Group.wake lazyNext Concrete.bytes st then return .cont st r else
    runTgIdle c st r

def runTgFuel : Nat → GSt → Run → Except String (GSt × Run × TgEnd)
  | 0, _, _ => throw "threadgroup scheduler fuel exhausted"
  | fuel + 1, st, r => do
    match ← runTgStep c st r with | .cont st r => runTgFuel fuel st r | .stop st r e => return (st, r, e)

def runTg (st : GSt) (r : Run) : Except String (GSt × Run × TgEnd) :=
  runTgFuel c (st.ths.size * (c.cap + 16) + 100000) st r

end

end AIRLean.Sem.Finder
