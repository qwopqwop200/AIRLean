import Std.Data.HashMap
import AIRLean.IR.Syntax
import AIRLean.IR.CFG
import AIRLean.IR.LowerDefs
import AIRLean.IR.EvalDomainDefs
import AIRLean.Sem.Layout
import AIRLean.Overflow.Model
import AIRLean.Overflow.DemandedGuardDefs

/-!
# From AIR to the overflow model

`lowerKernel` turns one kernel of an AIR module into a `Prog`. Every function here is total
(operands, conditions, and rematerialisation take fuel; loops are bounded `for`s), reusing
`AIRLean.IR.LowerDefs` (`classifyIntrinsic`, `parseCastOp?`, `valueTy`),
`AIRLean.IR.EvalDomainDefs` (`planGep`, `evalGepM`, `evalGepFromM`, `extractAggAt`, `insertAggAt`,
`liftVec2M`, `evalShuffleM`, `mapRangeM`), and `AIRLean.IR.CFG` (`termTargets`).
Soundness proofs live in `Overflow/LowerProof.lean` and `Overflow/LowerSpec.lean`.
Register 0 is never written: the analysis uses it to mark unreachable blocks.
-/

namespace AIRLean.Overflow
open AIRLean.IR

/-- The context of one analysis: free sizes (realism assumptions) or a recorded launch. -/
structure Ctx where
  recorded : Bool := false
  recv : Std.HashMap (Nat × Nat × Nat) Int := {}
  fc : Std.HashMap String (Option Int) := {}
  tptg : Array Nat := #[1, 1, 1]
  tgpg : Array Nat := #[1, 1, 1]
  tpg : Array Nat := #[1, 1, 1]

inductive RV where
  | int (w : Nat) (o : Opnd)
  | ptr (root : Option Nat) (off : Opnd)
  | gptr (name : String)
  | vec (lanes : Array RV)
  | agg (elems : Array RV)
  | slot (name : String) (off : Opnd)
  | none
  deriving Inhabited, Repr

structure AccInfo where
  id : Nat
  line : Nat
  kind : String
  arg : Nat
  size : Nat
  off : Opnd
  deriving Inhabited, Repr

structure LS where
  nregs : Nat := 1
  vals : Std.HashMap String RV := {}
  blocks : Array (Array Ins) := #[]
  lines : Array (Array Nat) := #[]
  flags : Array (Array (List String)) := #[]
  cur : Nat := 0
  line : Nat := 0
  fl : List String := []
  pre : Array Ins := #[]
  post : Array Ins := #[]
  keys : Std.HashMap String Nat := {}
  keyOf : Array (Nat × String) := #[]
  data : Array Nat := #[]
  accs : Array AccInfo := #[]
  builtins : Std.HashMap String Opnd := {}
  slotMem : Std.HashMap (String × Int) (Nat × RV) := {}
  singleSlotMem : Std.HashMap (String × Int) (Nat × RV) := {}
  demandedGuards : Array DemandedSite := #[]
  rematGuards : Array DemandedSite := #[]

abbrev LM := StateT LS (Except String)

structure Env where
  m : Module
  f : Function
  k : KernelInfo
  ctx : Ctx
  defs : Std.HashMap String Instr
  labels : Std.HashMap String Nat
  roots : Std.HashMap String (Option Nat)
  L : AIRLean.Sem.Layout
  ivs : Std.HashMap String Bool := {}
  singleStoreSlots : Std.HashMap (String × Int) Nat := {}
  escapingSlots : Std.HashSet String := {}
  writtenSlots : Std.HashSet String := {}
  doms : Array Nat := #[]

/-! ### Layout & emitting -/

def layoutErr {α : Type} : AIRLean.Sem.R α → Except String α
  | .ok a => .ok a
  | .error f => .error s!"layout: {repr f}"

def info (e : Env) (t : Ty) : Except String (Nat × Nat × Nat) := do
  let i ← layoutErr (e.L.info t)
  return (i.size, i.align, i.alloc)

def newReg : LM Nat := modifyGet fun s => (s.nregs, { s with nregs := s.nregs + 1 })

def emit (i : Ins) : LM Unit := modify fun s =>
  { s with blocks := s.blocks.modify s.cur (·.push i), lines := s.lines.modify s.cur (·.push s.line),
           flags := s.flags.modify s.cur (·.push s.fl) }

def lift {α} : Except String α → LM α
  | .ok a => pure a
  | .error e => throw e

/-- Realism range of a source of `w` bits (`signed`, `nonneg`). -/
def srcRange (w : Nat) (signed nonneg : Bool) : Int × Int :=
  if w == 1 then (0, 1)
  else if w > 40 then (if nonneg || !signed then 0 else -2 ^ 40, 2 ^ 40 - 1)
  else if signed then (if nonneg then 0 else -2 ^ (w - 1), 2 ^ (w - 1) - 1)
  else (0, 2 ^ w - 1)

/-- The register of source `key`, havocked once in the prelude. -/
def source (key : String) (lo hi : Int) (data : Bool := false) : LM Nat := do
  match (← get).keys.get? key with
  | some r => return r
  | none =>
    let r ← newReg
    modify fun s => { s with pre := s.pre.push (.havoc r lo hi), keys := s.keys.insert key r,
                             keyOf := s.keyOf.push (r, key),
                             data := if data then s.data.push r else s.data }
    return r

def dataVal (w : Nat) : LM Opnd := do
  let r ← newReg
  let (lo, hi) := srcRange w true false
  emit (.havoc r lo hi)
  modify fun s => { s with data := s.data.push r }
  return .r r

/-- Untracked value (uninlined helper call or unforwarded written stack alloca): wider havoc +
`sext` so `cleanSet` never marks it clean while `data` avoids spurious `DEFINITE` wraps. -/
def unprovenVal (w : Nat) : LM Opnd := do
  let r ← newReg
  let bw := max 1 (min w 64)
  let bound : Int := 2 ^ bw
  emit (.havoc r (-bound) bound)
  modify fun s => { s with data := s.data.push r }
  let d ← newReg
  emit (.sext d bw (.r r))
  return .r d

def ring (op : ROp) (a b : Opnd) : LM Opnd := do
  match a, b with
  | .k x, .k y => return .k (op.f x y)
  | _, _ => let d ← newReg; emit (.ring op d a b); return .r d

def isData : Opnd → LM Bool
  | .r r => return (← get).data.contains r
  | .k _ => return false

def freshData (lo hi : Int) : LM Opnd := do
  let r ← newReg
  emit (.havoc r lo hi)
  modify fun s => { s with data := s.data.push r }
  return .r r

def sextO (w : Nat) (a : Opnd) : LM Opnd := do
  match a with
  | .k x => return .k (canonS w x)
  | _ =>
    if ← isData a then return ← freshData (-2 ^ (w - 1)) (2 ^ (w - 1) - 1)
    let d ← newReg; emit (.sext d w a); return .r d

def zextO (w : Nat) (a : Opnd) : LM Opnd := do
  match a with
  | .k x => return .k (canonU w x)
  | _ =>
    if ← isData a then return ← freshData 0 (2 ^ w - 1)
    let d ← newReg; emit (.zext d w a); return .r d

def normK (signed : Bool) (w : Nat) : Opnd → Opnd
  | .k v => .k (if signed then canonS w v else canonU w v)
  | a => a

/-- Range `anch` gives a fresh data havoc standing for an operation on opaque data. -/
def anchRange (op : AOp) (w : Nat) (a b : Opnd) : Int × Int :=
  let full : Int × Int := if op.signedRes then (-2 ^ (w - 1), 2 ^ (w - 1) - 1) else (0, 2 ^ w - 1)
  match op, a, b with
  | .and, .k c, _ | .and, _, .k c => if 0 ≤ c then (0, c) else full
  | .urem, _, .k c => if 0 < c then (0, c - 1) else full
  | .udiv, _, .k c => if 0 < c then (0, (2 ^ w - 1) / c) else full
  | _, _, _ => full

def anch (op : AOp) (w : Nat) (a b : Opnd) : LM Opnd := do
  let a := normK op.signedRes w a
  let b := normK op.signedRes w b
  match a, b with
  | .k x, .k y => if poisonK op w x y then pure () else return .k (op.f w x y 0)
  | _, _ => pure ()
  if (← isData a) || (← isData b) then
    let (lo, hi) := anchRange op w a b
    return ← freshData lo hi
  let d ← newReg
  emit (.anch op d w a b)
  return .r d
where
  poisonK (op : AOp) (w : Nat) (x y : Int) : Bool :=
    match op with
    | .udiv | .urem => y == 0
    | .sdiv | .srem =>
      canonS w y == 0 || (w > 0 && canonS w x == -pw (w - 1) && canonS w y == -1)
    | .lshr | .ashr | .shl => decide (w ≤ canonU w y)
    | _ => false

/-! ### Values, domains, and GEP -/

def _root_.AIRLean.IR.Value.ty : Value → Ty := IR.Lower.valueTy

def bitsOf (m : Module) : Ty → Option Nat
  | .int b => some b
  | t => match m.resolve t with | .int b => some b | _ => none

private def isSignedTypeName (tn : String) : Bool :=
  !(["u", "unsigned", "size_t", "bool"].any (tn.startsWith ·))

def builtinShort : String → String
  | "air.thread_position_in_grid" => "tid" | "air.threadgroup_position_in_grid" => "tgid"
  | "air.thread_position_in_threadgroup" => "lid" | "air.threads_per_threadgroup" => "tptg"
  | "air.threadgroups_per_grid" => "tgpg" | "air.threads_per_grid" => "tpg"
  | "air.thread_index_in_threadgroup" => "lindex" | "air.thread_index_in_simdgroup" => "lane"
  | "air.simdgroup_index_in_threadgroup" => "sgid" | "air.simdgroups_per_threadgroup" => "sgptg"
  | "air.threads_per_simdgroup" => "tpsg" | "air.thread_execution_width" => "tew"
  | "air.thread_index_in_quadgroup" => "qlane" | "air.quadgroup_index_in_threadgroup" => "qgid"
  | "air.quadgroups_per_threadgroup" => "qgptg"
  | "air.dispatch_threads_per_threadgroup" => "dtptg"
  | "air.dispatch_simdgroups_per_threadgroup" => "dsgptg"
  | "air.dispatch_quadgroups_per_threadgroup" => "dqgptg"
  | "air.dispatch_threadgroups_per_grid" => "dtgpg" | "air.grid_size" => "gsize"
  | "air.grid_origin" => "gorigin"
  | b => b.replace "air." ""

def builtinRange (base : String) (w : Nat) : Int × Int :=
  let top : Int := 2 ^ w - 1
  let r : Int × Int := match base with
    | "lane" | "sgid" => (0, 31) | "qlane" => (0, 3) | "qgid" => (0, 255)
    | "lindex" | "lid" => (0, 1023)
    | "tpsg" | "tew" | "sgptg" | "dsgptg" | "qgptg" | "dqgptg" | "tptg" | "dtptg" => (1, 1024)
    | "tgpg" | "tpg" | "dtgpg" | "gsize" => (1, 2 ^ 31 - 1)
    | "tid" | "tgid" => (0, 2 ^ 31 - 1)
    | _ => (0, top)
  (r.1, min r.2 top)

def axes : Array String := #["x", "y", "z"]

def builtinVal (e : Env) (base ax : String) (w : Nat) : LM Opnd := do
  let key := s!"{base}.{ax}"
  match (← get).builtins.get? key with
  | some r => return r
  | none =>
    let r ← if e.ctx.recorded then source key 0 (2 ^ w - 1) true
      else let (lo, hi) := builtinRange base w; source key lo hi
    modify fun s => { s with builtins := s.builtins.insert key (.r r) }
    return .r r

def paramVal (e : Env) (idx : Nat) (p : Param) : LM RV := do
  let ka := e.k.args[idx]?
  match p.ty with
  | .ptr _ _ =>
    match ka with
    | some a => if a.kind == .buffer then return .ptr (some idx) (.k 0) else return .ptr none (.k 0)
    | none => return .ptr none (.k 0)
  | t =>
    match ka with
    | some a =>
      if a.kind == .builtin then
        let base := builtinShort (a.builtin.getD "")
        match e.m.resolve t with
        | .vec n et =>
          let w := (bitsOf e.m et).getD 32
          .vec <$> IR.EvalDomain.mapRangeM n fun i _ =>
            RV.int w <$> builtinVal e base (axes.getD i "w") w
        | .int w => return .int w (← builtinVal e base "x" w)
        | _ => return .none
      else match bitsOf e.m t with
        | some w =>
          let nm := if a.name.isEmpty then s!"arg{idx}" else a.name
          let (lo, hi) := srcRange w (isSignedTypeName a.typeName) true
          return .int w (.r (← source s!"p:{nm}" lo hi e.ctx.recorded))
        | none => return .none
    | none => return .none

/-- Shared total type-directed `RV` constructor for `alloc`, `undef`/`poison`, `zero`,
`unprovenOf`, `dataOf`, and aggregate initialization. -/
def buildOfTy (e : Env) (onInt : Nat → LM RV) (onPtr : LM RV := pure .none)
    (doAgg : Bool := true) : Nat → Ty → LM RV
  | 0, _ => pure .none
  | fuel + 1, t =>
    match e.m.resolve t with
    | .int w => onInt w
    | .ptr _ _ => onPtr
    | .vec n et => match bitsOf e.m et with
      | some w => .vec <$> IR.EvalDomain.mapRangeM n fun _ _ => onInt w
      | none => pure .none
    | .struct fs _ =>
      if doAgg then .agg <$> IR.EvalDomain.mapRangeM fs.length fun i hi =>
        buildOfTy e onInt onPtr true fuel fs[i]
      else pure .none
    | .arr n et =>
      if doAgg && n ≤ 32 then .agg <$> IR.EvalDomain.mapRangeM n fun _ _ =>
        buildOfTy e onInt onPtr true fuel et
      else pure .none
    | _ => pure .none

def alloc (e : Env) (name : String) (t : Ty) : LM RV :=
  buildOfTy e (fun w => do return .int w (.r (← newReg)))
    (do return .ptr ((e.roots.get? name).join) (.r (← newReg))) true 6 t

def dataOf (e : Env) (t : Ty) : LM RV :=
  buildOfTy e (fun w => do return .int w (← dataVal w)) (pure (.ptr none (.k 0))) false 2 t

def unprovenOf (e : Env) (t : Ty) : LM RV :=
  buildOfTy e (fun w => do return .int w (← unprovenVal w)) (pure (.ptr none (.k 0))) true 6 t

private def rvAggDomain : IR.EvalDomain.AggDomain RV Option where
  asAgg? | .agg elems => some elems | _ => none
  mkAgg := .agg
  fail _ := none

def aggGet (v : RV) (idxs : List Nat) : Option RV :=
  IR.EvalDomain.extractAggAt rvAggDomain v idxs

def aggSet (v : RV) (idxs : List Nat) (val : RV) : Option RV :=
  IR.EvalDomain.insertAggAt rvAggDomain v idxs val

private def rvVecDomain : IR.EvalDomain.VecDomain RV LM where
  asVec? | .vec xs => some xs | _ => none
  mkVec := .vec
  fail _ := pure .none

def lanewise (f : RV → RV → LM RV) : RV → RV → LM RV :=
  IR.EvalDomain.liftVec2M rvVecDomain f

def lookup (e : Env) (name : String) (t : Ty) : LM RV := do
  match (← get).vals.get? name with
  | some v => return v
  | none =>
    let v ← match e.f.params.findIdx? (·.name == name) with
      | some i => paramVal e i (e.f.params[i]!)
      | none => alloc e name t
    modify fun s => { s with vals := s.vals.insert name v }
    return v

def sext64 (w : Nat) (x : Opnd) : LM Opnd := if w < 64 then sextO w x else pure x
def scaleBy (size : Nat) (x : Opnd) : LM Opnd := if size == 1 then pure x else ring .mul x (.k size)

/-- `off + sext(iv) * size` for a GEP index `iv` lowered by `val` (`none`: not an integer). -/
def gepScale (val : Value → LM RV) (iv : Value) (size : Nat) (off : Opnd) : LM (Option Opnd) := do
  match ← val iv with
  | .int w x => some <$> (ring .add off =<< scaleBy size =<< sext64 w x)
  | _ => return none

/-- Extract constant integer value of GEP index `pos` for `IR.EvalDomain.planGep`. -/
def constIdxOf (idx : List Value) (pos : Nat) : Option Int :=
  match idx[pos]? with | some (.int _ k) => some k | _ => none

/-- `IR.EvalDomain.GepDomain` adapter for `Overflow.Lower`. -/
def gepDomain (val : Value → LM RV) : IR.EvalDomain.GepDomain Value (Option Opnd) LM where
  zero := pure (some (.k 0))
  addConst
    | some off, fo => some <$> ring .add off (.k fo)
    | none, _ => pure none
  addScaled
    | some off, iv, sz => gepScale val iv sz off
    | none, _, _ => pure none

/-- Shared multi-index GEP offset lowering via `IR.EvalDomain.planGep` + `evalGepFromM`. -/
def gepOff (e : Env) (val : Value → LM RV) (src : Ty) (idx : List Value) (off : Opnd) :
    LM (Option Opnd) := do
  let (steps, _) ← lift (IR.EvalDomain.planGep e.L src idx.length (constIdxOf idx))
  IR.EvalDomain.evalGepFromM (gepDomain val) (fun pos => pure (idx.getD pos (.undef .void)))
    (some off) steps

/-- `getelementptr` on kernel buffer pointers (`gepWith_spec`). -/
def gepWith (e : Env) (val : Value → LM RV) (src : Ty) (base : Value) (idx : List Value) : LM RV := do
  match ← val base with
  | .ptr root off =>
    match ← gepOff e val src idx off with
    | some o => return .ptr root o
    | none => return .ptr none (.k 0)
  | .gptr g => return .gptr g
  | _ => return .ptr none (.k 0)

def gepRV (e : Env) (val : Value → LM RV) (src : Ty) (base : Value) (idx : List Value) : LM RV := do
  match ← val base with
  | .slot s off =>
    match ← gepOff e val src idx off with
    | some o => return .slot s o
    | none => return .slot s (.r 0)
  | .ptr root off =>
    match ← gepOff e val src idx off with
    | some o => return .ptr root o
    | none => return .ptr none (.k 0)
  | .gptr g => return .gptr g
  | _ => return .ptr none (.k 0)

def valueFuel : Nat := 32

def valueF (e : Env) : Nat → Value → LM RV
  | 0, _ => pure .none
  | _ + 1, .local n t => lookup e n t
  | _ + 1, .int t v => match bitsOf e.m t with | some w => pure (.int w (.k v)) | none => pure .none
  | _ + 1, .null _ => pure (.ptr none (.k 0))
  | _ + 1, .global n _ => pure (.gptr n)
  | k + 1, .undef t | k + 1, .poison t =>
    buildOfTy e (fun w => do return .int w (← dataVal w)) (pure .none) true (k + 1) t
  | k + 1, .zero t =>
    buildOfTy e (fun w => pure (.int w (.k 0))) (pure .none) true (k + 1) t
  | k + 1, .agg t es => do
    match e.m.resolve t with
    | .vec _ _ => return .vec (← es.toArray.mapM (valueF e k))
    | .struct _ _ | .arr _ _ => return .agg (← es.toArray.mapM (valueF e k))
    | _ => return .none
  | k + 1, .cexpr _ (.cast op v) =>
    match IR.Lower.parseCastOp? op with
    | some .bitcast | some .addrspacecast => valueF e k v
    | _ => pure .none
  | k + 1, .cexpr _ (.gep src _ base idx) => gepRV e (valueF e k) src base idx
  | _ + 1, _ => pure .none

def value (e : Env) : Value → LM RV := valueF e valueFuel

/-! ### Conditions -/

def nz (w : Nat) (o : Opnd) : Cond := .cmp .ne w o (.k 0)

def predOf : ICmp → Pred
  | .eq => .eq | .ne => .ne | .ugt => .ugt | .uge => .uge | .ult => .ult | .ule => .ule
  | .sgt => .sgt | .sge => .sge | .slt => .slt | .sle => .sle

def condLeaf (e : Env) (v : Value) : LM Cond := do
  match ← value e v with
  | .int w o => return nz w o
  | _ => return nz 1 (← dataVal 1)

def cond (e : Env) : Nat → Value → LM Cond
  | _, .int _ b => return .lit (b != 0)
  | d + 1, .local n t => do
    if let some i := e.defs.get? n then
      match i.op with
      | .icmp p a b =>
        match ← value e a, ← value e b with
        | .int w x, .int _ y =>
          let pr := predOf p
          return .cmp pr w (normK pr.signed w x) (normK pr.signed w y)
        | _, _ => pure ()
      | .bin .and a b => if i.ty matches .int 1 then return .and (← cond e d a) (← cond e d b)
      | .bin .or a b => if i.ty matches .int 1 then return .or (← cond e d a) (← cond e d b)
      | .bin .xor a (.int _ 1) => if i.ty matches .int 1 then return .not (← cond e d a)
      | .select c (.int _ 1) b => if i.ty matches .int 1 then return .or (← cond e d c) (← cond e d b)
      | .select c a (.int _ 0) => if i.ty matches .int 1 then return .and (← cond e d c) (← cond e d a)
      | _ => pure ()
    condLeaf e (.local n t)
  | _, v => condLeaf e v

/-! ### Instructions -/

def copyLane : RV → RV → LM Unit
  | .int _ (.r d), .int _ o | .ptr _ (.r d), .ptr _ o => emit (.copy d o)
  | .int w (.r d), _ => do emit (.copy d (← dataVal w))
  | _, _ => pure ()

def copyIntoF : Nat → RV → RV → LM Unit
  | 0, x, y => copyLane x y
  | fuel + 1, .vec a, .vec b | fuel + 1, .agg a, .agg b => do
    for (x, y) in a.toList.zip b.toList do copyIntoF fuel x y
  | _, x, y => copyLane x y

def copyInto (x y : RV) : LM Unit := copyIntoF 6 x y

def define (name : String) (v : RV) : LM Unit := do
  match (← get).vals.get? name with
  | none => modify fun s => { s with vals := s.vals.insert name v }
  | some old => copyInto old v

def tzNat (x : Nat) : Nat := Id.run do
  let mut n := 0; let mut x := x
  for _ in [0:64] do
    if x % 2 == 0 && n < 64 then x := x / 2; n := n + 1
  return n

def trailingZeros (e : Env) : Nat → Value → Nat
  | _, .int _ v => if v == 0 then 64 else tzNat v.natAbs
  | 0, _ => 0
  | depth + 1, .local n _ =>
    match e.defs.get? n with
    | some i => match i.op with
      | .bin .shl a (.int _ c) => c.toNat + trailingZeros e depth a
      | .bin .mul a b => trailingZeros e depth a + trailingZeros e depth b
      | .bin .and a b => max (trailingZeros e depth a) (trailingZeros e depth b)
      | .cast .zext a _ | .cast .sext a _ => trailingZeros e depth a
      | _ => 0
    | none => 0
  | _, _ => 0

def tzDepth : Nat := 5

/-- Match an SSA definition `a = shl x0, c` for `(x << c) >> c` lowering. -/
def shlMatch? (e : Env) (a : Value) (c : Int) : Option Value :=
  match a with
  | .local n _ => match e.defs.get? n with
    | some i => match i.op with
      | .bin .shl x0 (.int _ c') => if c' == c then some x0 else none
      | _ => none
    | none => none
  | _ => none

def binInt (e : Env) (val : Value → LM RV) (op : BinOp) (w : Nat) (a b : Value) (x y : Opnd) : LM Opnd := do
  match op with
  | .add => ring .add x y
  | .sub => ring .sub x y
  | .mul => ring .mul x y
  | .shl => match y with
    | .k c => if 0 ≤ c ∧ c < w then ring .mul x (.k (2 ^ c.toNat)) else anch .shl w x y
    | _ => anch .shl w x y
  | .lshr | .ashr =>
    match y with
    | .k c =>
      match shlMatch? e a c with
      | some x0 =>
        if 0 < c ∧ c < w then
          match ← val x0 with
          | .int _ o =>
            if op == .ashr then return ← sextO (w - c.toNat) o
            else return ← anch .and w o (.k (2 ^ (w - c.toNat) - 1))
          | _ => pure ()
      | none => pure ()
      if op == .lshr then
        if 0 ≤ c ∧ c < w then anch .udiv w x (.k (2 ^ c.toNat)) else anch .lshr w x y
      else anch .ashr w x y
    | _ => anch (if op == .lshr then .lshr else .ashr) w x y
  | .or =>
    match y with
    | .k c => if 0 ≤ c ∧ c < 2 ^ (trailingZeros e tzDepth a) then ring .add x y else anch .or w x y
    | _ => anch .or w x y
  | .and => anch .and w x y
  | .xor => anch .xor w x y
  | .udiv => anch .udiv w x y
  | .urem => anch .urem w x y
  | .sdiv => anch .sdiv w x y
  | .srem => anch .srem w x y
  | _ => throw "float operation on integers"

/-- Classify integer min/max intrinsics via `AIRLean.IR.Lower.classifyIntrinsic`. -/
def minmax? (callee : String) : Option AOp :=
  match IR.Lower.classifyIntrinsic callee with
  | .intBin .smin => some .smin | .intBin .umin => some .umin
  | .intBin .smax => some .smax | .intBin .umax => some .umax
  | _ => none

/-- Metadata/lifetime/uniformity intrinsics ignored by escape/access tracking. -/
def isSkipCall (callee : String) : Bool :=
  match IR.Lower.classifyIntrinsic callee with
  | .nop | .lifetime _ | .builtinGetter "is_uniform" => true
  | _ => false

def castRV (op : CastOp) (dst : Ty) (m : Module) : RV → LM RV
  | .int ws x => do
    match bitsOf m dst with
    | some wd =>
      match op with
      | .zext => return .int wd (← zextO ws x)
      | .sext => return .int wd (← sextO ws x)
      | .trunc =>
        if wd == 1 && wd ≤ ws then return .int wd (← anch .and ws x (.k (2 ^ wd - 1)))
        else return .int wd x
      | .bitcast => if wd == ws then return .int wd x else return .int wd (← dataVal wd)
      | _ => return .int wd (← dataVal wd)
    | none => return .none
  | _ => match bitsOf m dst with
    | some wd => return .int wd (← dataVal wd)
    | none => return .none

def recordShiftGuard (e : Env) (inRemat : Bool) (op : BinOp) (w : Nat)
    (a b : Value) (x y res : Opnd) : LM Unit := do
  if w ≤ 1 then return
  if let some (k, left) := shiftOf op (constOfVal b) (constOfVal a) w then
    let count := shrunkIn e.m e.defs (w - k) (if left then a else b)
    if (count.map (· != 0)).getD true then
      let reg? := match res with | .r r => some r | .k _ => none
      let site : DemandedSite :=
        { accId := none, reg := reg?, opnd := if left then x else y, kind := .shrunkShift w k count }
      modify fun s =>
        if inRemat then { s with rematGuards := s.rematGuards.push site }
        else { s with demandedGuards := s.demandedGuards.push site }

def recordTruncGuard (e : Env) (inRemat : Bool) (v : Value) (ws wd : Nat) (x : Opnd) : LM Opnd := do
  if 1 < wd && wd < ws then
    let count := zextIn e.m e.defs wd v
    if (count.map (· != 0)).getD true then
      if inRemat then
        let site : DemandedSite := { accId := none, reg := none, opnd := x, kind := .zextTrunc wd count }
        modify fun s => { s with rematGuards := s.rematGuards.push site }
        return x
      else
        let d ← newReg; emit (.copy d x)
        let site : DemandedSite := { accId := none, reg := some d, opnd := x, kind := .zextTrunc wd count }
        modify fun s => { s with demandedGuards := s.demandedGuards.push site }
        return .r d
  return x

/-- Resolve pointer root of SSA name `n` without collapsing an explicit mixed/unknown root
(`some none`) into unvisited (`none`). Proved in `Overflow/LowerSpec.lean`. -/
def resolveRoot (roots : Std.HashMap String (Option Nat)) (n : String) (fallback : Option Nat) :
    Option Nat :=
  match roots.get? n with | some known => known | none => fallback

def selectRV (c : Cond) : RV → RV → LM RV
  | .int w x, .int _ y => do
    if let (.k u, .k v) := (x, y) then if u == v then return .int w (.k u)
    let d ← newReg; emit (.select d c x y); return .int w (.r d)
  | .ptr r1 x, .ptr r2 y => do
    if r1.isSome && r1 == r2 then
      let d ← newReg; emit (.select d c x y); return .ptr r1 (.r d)
    else return .ptr none (.k 0)
  | _, _ => return .none

def rematDef (e : Env) (again : Value → LM RV) (v : Value) (n : String) (t : Ty) (i : Instr) : LM RV := do
  match i.op with
  | .bin op a b =>
    match e.m.resolve i.ty with
    | .int w =>
      if w == 1 then return ← value e v
      match ← again a, ← again b with
      | .int _ x, .int _ y =>
        let r ← binInt e again op w a b x y
        recordShiftGuard e true op w a b x y r
        return .int w r
      | _, _ => value e v
    | _ => value e v
  | .cast op a dst =>
    match op with
    | .zext | .sext | .trunc =>
      match ← again a with
      | .int ws x =>
        let r ← castRV op dst e.m (.int ws x)
        if op == .trunc then
          if let some wd := bitsOf e.m dst then let _ ← recordTruncGuard e true a ws wd x
        return r
      | _ => value e v
    | .bitcast | .addrspacecast =>
      match ← again a with
      | .ptr r o => return .ptr (resolveRoot e.roots n r) o
      | .slot s o => return .slot s o
      | _ => value e v
    | _ => value e v
  | .gep src base idx =>
    match ← gepRV e again src base idx with
    | .ptr _ o => return .ptr ((e.roots.get? n).join) o
    | x => return x
  | .extractvalue agg idxs =>
    match aggGet (← again agg) idxs with | some r => return r | none => value e v
  | .insertvalue agg elt idxs =>
    match aggSet (← again agg) idxs (← again elt) with | some r => return r | none => value e v
  | .freeze a => again a
  | .select c a b =>
    match e.m.resolve t with
    | .int _ | .ptr _ _ => do
      let cd ← cond e 2 c
      match ← again a, ← again b with
      | .int w x, .int _ y => let d ← newReg; emit (.select d cd x y); return .int w (.r d)
      | .ptr r1 x, .ptr r2 y =>
        if r1.isSome && r1 == r2 then let d ← newReg; emit (.select d cd x y); return .ptr r1 (.r d)
        else value e v
      | _, _ => value e v
    | _ => value e v
  | .call callee _ [a, b] _ =>
    match minmax? callee, ← again a, ← again b with
    | some op, .int w x, .int _ y => return .int w (← anch op w x y)
    | _, _, _ => value e v
  | _ => value e v

def remat (e : Env) : Nat → Value → LM RV
  | depth + 1, .local n t => do
    match e.defs.get? n with
    | none => value e (.local n t)
    | some i =>
      let saved := ((← get).line, (← get).fl)
      modify fun s => { s with line := i.line, fl := i.flags.filter (fun f => f == "nsw" || f == "nuw") }
      let r ← rematDef e (remat e depth) (.local n t) n t i
      modify fun s => { s with line := saved.1, fl := saved.2 }
      return r
  | _, v => value e v

def access (e : Env) (kind : String) (ptr : Value) (t : Ty) : LM Unit := do
  modify fun s => { s with rematGuards := #[] }
  match ← remat e 64 ptr with
  | .ptr (some idx) off =>
    let size := match info e t with | .ok (n, _, _) => max 1 n | .error _ => 1
    let id := (← get).accs.size
    emit (.acc id off)
    modify fun s =>
      let tagged := s.rematGuards.map fun g => { g with accId := some id }
      { s with accs := s.accs.push ⟨id, s.line, kind, idx, size, off⟩,
               demandedGuards := s.demandedGuards ++ tagged, rematGuards := #[] }
  | _ => modify fun s => { s with rematGuards := #[] }

private def knownScalarIntTypes : List String :=
  ["char", "short", "int", "long", "long long", "signed char", "signed short", "signed int",
   "signed long", "signed long long", "int8", "int16", "int32", "int64", "int8_t", "int16_t",
   "int32_t", "int64_t", "ptrdiff_t", "intptr_t", "uchar", "ushort", "uint", "ulong",
   "unsigned char", "unsigned short", "unsigned int", "unsigned long", "unsigned long long",
   "uint8", "uint16", "uint32", "uint64", "uint8_t", "uint16_t", "uint32_t", "uint64_t",
   "size_t", "uintptr_t", "bool", "char2", "char3", "char4", "short2", "short3", "short4",
   "int2", "int3", "int4", "long2", "long3", "long4", "uchar2", "uchar3", "uchar4",
   "ushort2", "ushort3", "ushort4", "uint2", "uint3", "uint4", "ulong2", "ulong3", "ulong4",
   "bool2", "bool3", "bool4"]

private def isKnownScalarIntType (tn : String) : Bool :=
  knownScalarIntTypes.contains tn.trimAscii.toString

def constLoad (e : Env) (idx off w : Nat) : LM Opnd := do
  let ka := e.k.args[idx]?
  let nm := match ka with | some a => if a.name.isEmpty then s!"buffer{idx}" else a.name | none => s!"buffer{idx}"
  let tn := ((ka.map (·.typeName)).getD "").trimAscii.toString
  let signed := isSignedTypeName tn
  let knownSign := off == 0 && isKnownScalarIntType tn
  let key := s!"c:{nm}+{off}:{w}"
  match e.ctx.recv.get? (idx, off, w) with
  | some v =>
    let vs := if w > 1 then canonS w v else canonU w v
    let vu := canonU w v
    if !knownSign && vs != vu then return .r (← source key vs vu true)
    let v := if signed && w > 1 then vs else vu
    return .r (← source key v v)
  | none =>
    let (lo, hi) := srcRange w signed true
    return .r (← source key lo hi e.ctx.recorded)

def invalidateSlot (s : String) : LM Unit := modify fun st =>
  { st with
    slotMem := st.slotMem.fold (fun acc k v => if k.1 == s then acc else acc.insert k v) {},
    singleSlotMem := st.singleSlotMem.fold (fun acc k v => if k.1 == s then acc else acc.insert k v) {} }

def dynConstLoad (e : Env) (idx w : Nat) : LM Opnd := do
  let signed := isSignedTypeName (((e.k.args[idx]?).map (·.typeName)).getD "")
  let (lo, hi) := srcRange w signed true
  let r ← newReg; emit (.havoc r lo hi)
  if e.ctx.recorded then modify fun s => { s with data := s.data.push r }
  return .r r

def rvMatchesTy (m : Module) : Nat → Ty → RV → Bool
  | 0, _, _ => false
  | fuel + 1, t, rv =>
    match m.resolve t, rv with
    | .int w, .int w' _ => w == w'
    | .ptr _ _, .ptr _ _ | .ptr _ _, .slot _ _ | .ptr _ _, .gptr _ => true
    | .vec n et, .vec xs => xs.size == n && xs.all (rvMatchesTy m fuel et)
    | .struct fs _, .agg xs =>
      fs.length == xs.size && (fs.zip xs.toList).all fun (ft, x) => rvMatchesTy m fuel ft x
    | .arr n et, .agg xs => xs.size == n && xs.all (rvMatchesTy m fuel et)
    | _, _ => false

def loadVal (e : Env) (t : Ty) (p : Value) : LM RV := do
  let pv ← value e p
  match pv with
  | .slot s (.k off) =>
    if !e.escapingSlots.contains s then
      if let some (sz, sv) := (← get).slotMem.get? (s, off) then
        if let .ok (loadSz, _, _) := info e t then
          if sz == loadSz && rvMatchesTy e.m 6 t sv then return sv
    if e.writtenSlots.contains s then return ← unprovenOf e t
  | .slot s _ => if e.writtenSlots.contains s then return ← unprovenOf e t
  | _ => pure ()
  let space := match p.ty with | .ptr _ a => a | _ => 0
  match e.m.resolve t with
  | .int w =>
    match pv with
    | .ptr (some idx) (.k off) => if space == 2 && 0 ≤ off then return .int w (← constLoad e idx off.toNat w)
    | .ptr (some idx) (.r _) => if space == 2 then return .int w (← dynConstLoad e idx w)
    | .gptr g =>
      if let some v := e.ctx.fc.get? g then
        match v with
        | some v => return .int w (.r (← source s!"fc:{g}" v v))
        | none =>
          let (lo, hi) := srcRange w true true
          return .int w (.r (← source s!"fc:{g}" lo hi e.ctx.recorded))
    | _ => pure ()
    return .int w (← dataVal w)
  | .vec n et =>
    match bitsOf e.m et with
    | some w =>
      let esz := max 1 (w / 8)
      .vec <$> IR.EvalDomain.mapRangeM n fun i _ => do
        let o ← match pv with
          | .ptr (some idx) (.k off) =>
            if space == 2 && 0 ≤ off then constLoad e idx (off.toNat + i * esz) w else dataVal w
          | .ptr (some idx) (.r _) => if space == 2 then dynConstLoad e idx w else dataVal w
          | _ => dataVal w
        return RV.int w o
    | none => return .none
  | .ptr _ _ => return .ptr none (.k 0)
  | _ => return .none

def condOp : BinOp → Value → Bool
  | .and, _ | .or, _ | .xor, .int _ 1 => true
  | _, _ => false

def instr (e : Env) (i : Instr) : LM Unit := do
  modify fun s => { s with line := i.line, fl := i.flags.filter (fun f => f == "nsw" || f == "nuw") }
  let res := i.res.getD ""
  let defn (v : RV) : LM Unit := if i.res.isSome then define res v else pure ()
  match i.op with
  | .bin op a b =>
    match e.m.resolve i.ty with
    | .int 1 =>
      if condOp op b then
        let d ← newReg; emit (.setc d (← cond e 1 (.local res i.ty))); defn (.int 1 (.r d))
      else match ← value e a, ← value e b with
        | .int _ x, .int _ y => defn (.int 1 (← binInt e (value e) op 1 a b x y))
        | _, _ => defn (.int 1 (← dataVal 1))
    | .int w =>
      match ← value e a, ← value e b with
      | .int _ x, .int _ y =>
        let r ← binInt e (value e) op w a b x y
        recordShiftGuard e false op w a b x y r
        defn (.int w r)
      | _, _ => defn (.int w (← dataVal w))
    | .vec _ et =>
      match bitsOf e.m et with
      | some w =>
        defn (← lanewise (fun x y => match x, y with
          | .int _ x, .int _ y =>
            if w == 1 then return .int 1 (← dataVal 1)
            else return .int w (← binInt e (value e) op w (.undef (.int w)) (.undef (.int w)) x y)
          | _, _ => return .int w (← dataVal w)) (← value e a) (← value e b))
      | none => defn .none
    | _ => defn .none
  | .icmp p a b =>
    match ← value e a, ← value e b with
    | .int _ _, .int _ _ =>
      let d ← newReg; emit (.setc d (← cond e 1 (.local res i.ty))); defn (.int 1 (.r d))
    | .ptr r1 x, .ptr r2 y =>
      if r1.isSome && r1 == r2 then
        let d ← newReg; emit (.setc d (.cmp (predOf p) 64 x y)); defn (.int 1 (.r d))
      else defn (.int 1 (← dataVal 1))
    | .vec xs, .vec ys =>
      let pr := predOf p
      defn (← lanewise (fun x y => do match x, y with
        | .int w x, .int _ y =>
          let d ← newReg; emit (.setc d (.cmp pr w (normK pr.signed w x) (normK pr.signed w y)))
          return .int 1 (.r d)
        | _, _ => return .int 1 (← dataVal 1)) (.vec xs) (.vec ys))
    | _, _ => defn (← dataOf e i.ty)
  | .select c a b =>
    match ← value e c with
    | .vec cs =>
      match ← value e a, ← value e b with
      | .vec xs, .vec ys =>
        defn (.vec (← IR.EvalDomain.mapRangeM xs.size fun k _ => do
          let ck ← match cs[k]? with
            | some (.int w o) => pure (nz w o)
            | _ => nz 1 <$> dataVal 1
          selectRV ck (xs.getD k .none) (ys.getD k .none)))
      | _, _ => defn .none
    | _ =>
      let cd ← cond e 2 c
      match ← value e a, ← value e b with
      | .vec xs, .vec ys => defn (← lanewise (selectRV cd) (.vec xs) (.vec ys))
      | x, y => defn (← selectRV cd x y)
  | .cast op v dst =>
    let isPtrCast := op == .bitcast || op == .addrspacecast
    match ← value e v with
    | .ptr r o => if isPtrCast then defn (.ptr (resolveRoot e.roots res r) o) else defn (← dataOf e dst)
    | .slot s o => if isPtrCast then defn (.slot s o) else defn (← dataOf e dst)
    | .gptr g => if isPtrCast then defn (.gptr g) else defn (← dataOf e dst)
    | .vec xs =>
      match e.m.resolve dst with
      | .vec n et => if n == xs.size then defn (.vec (← xs.mapM (castRV op et e.m))) else defn (← dataOf e dst)
      | _ => defn (← dataOf e dst)
    | x =>
      if op == .inttoptr then defn (.ptr none (.k 0))
      else match op, x, bitsOf e.m dst with
        | .trunc, .int ws xo, some wd =>
          if wd == 1 && wd ≤ ws then defn (← castRV op dst e.m (.int ws xo))
          else defn (.int wd (← recordTruncGuard e false v ws wd xo))
        | _, _, _ => defn (← castRV op dst e.m x)
  | .freeze a => defn (← value e a)
  | .phi _ => do
    let v ← lookup e res i.ty
    if let (some signed, .int w (.r d)) := (e.ivs.get? res, v) then
      let (lo, hi) : Int × Int := if signed then (-2 ^ (w - 1), 2 ^ (w - 1) - 1) else (0, 2 ^ w - 1)
      emit (.assume (.rng (.r d) lo hi))
  | .gep src base idx => defn (← gepRV e (value e) src base idx)
  | .load t p _ => access e "load" p t; defn (← loadVal e t p)
  | .store v p _ =>
    access e "store" p v.ty
    match ← value e p with
    | .slot s (.k off) =>
      if !e.escapingSlots.contains s then
        match info e v.ty with
        | .ok (sz, _, _) =>
          if sz > 0 then
            let sv ← value e v; let hi := off + sz
            modify fun st =>
              let m : Std.HashMap (String × Int) (Nat × RV) := st.slotMem.fold (fun acc k entry =>
                if k.1 == s && k.2 < hi && off < k.2 + entry.1 then acc else acc.insert k entry) {}
              let sm := if e.singleStoreSlots.get? (s, off) == some st.cur then
                st.singleSlotMem.insert (s, off) (sz, sv) else st.singleSlotMem
              { st with slotMem := m.insert (s, off) (sz, sv), singleSlotMem := sm }
          else invalidateSlot s
        | .error _ => invalidateSlot s
    | .slot s _ => invalidateSlot s
    | _ => pure ()
  | .atomicrmw _ p v _ => access e "atomicrmw" p v.ty; defn (← dataOf e i.ty)
  | .cmpxchg p _ n _ _ _ => access e "cmpxchg" p n.ty; defn .none
  | .call callee _ args _ =>
    match minmax? callee, args with
    | some op, [a, b] =>
      match ← value e a, ← value e b with
      | .int w x, .int _ y => defn (.int w (← anch op w x y))
      | _, _ => defn (← dataOf e i.ty)
    | _, _ =>
      let skip := isSkipCall callee
      if !skip then
        for a in args do
          let av ← value e a
          if let .slot s _ := av then invalidateSlot s
          if let .ptr pt as := a.ty then
            if as == 1 || as == 2 then access e s!"call {callee}" a pt
      if i.res.isSome then
        let uninlined := !skip && ((e.m.function? callee).isSome ||
          !(callee.startsWith "air." || callee.startsWith "llvm."))
        if uninlined then defn (← unprovenOf e i.ty) else defn (← dataOf e i.ty)
  | .extractvalue agg idxs =>
    match aggGet (← value e agg) idxs with | some r => defn r | none => defn (← unprovenOf e i.ty)
  | .insertvalue agg elt idxs =>
    let a ← match ← value e agg with
      | .agg es => pure (.agg es)
      | _ => buildOfTy e (fun w => do return .int w (← dataVal w)) (pure (.ptr none (.k 0))) true 6 i.ty
    match aggSet a idxs (← value e elt) with | some r => defn r | none => defn (← unprovenOf e i.ty)
  | .extractelement v idx =>
    match ← value e v, ← value e idx with
    | .vec xs, .int _ (.k k) =>
      match xs[k.toNat]? with
      | some x => if 0 ≤ k then defn x else defn (← dataOf e i.ty)
      | none => defn (← dataOf e i.ty)
    | _, _ => defn (← dataOf e i.ty)
  | .insertelement v elt idx =>
    match ← value e v, ← value e idx with
    | .vec xs, .int _ (.k k) =>
      if 0 ≤ k ∧ k.toNat < xs.size then defn (.vec (xs.set! k.toNat (← value e elt)))
      else defn (← dataOf e i.ty)
    | _, _ => defn (← dataOf e i.ty)
  | .shufflevector a b mask =>
    match ← value e a, ← value e b with
    | .vec xs, .vec ys =>
      let et := match e.m.resolve i.ty with | .vec _ t => t | t => t
      let out ← IR.EvalDomain.evalShuffleM xs ys mask (dataOf e et) (fun _ =>
        IR.EvalDomain.mapRangeM mask.length fun _ _ => dataOf e et)
      defn (.vec out)
    | _, _ => defn (← dataOf e i.ty)
  | .alloca _ _ _ => defn (.slot res (.k 0))
  | .fcmp _ _ _ => defn (← dataOf e i.ty)
  | _ => if i.res.isSome then defn (← dataOf e i.ty) else pure ()

/-! ### Blocks, phis, CFG, and prelude -/

def laneMoves : RV → RV → List (Nat × Opnd)
  | .int _ (.r d), .int _ o | .ptr _ (.r d), .ptr _ o => [(d, o)]
  | _, _ => []

def phiMovesF : Nat → RV → RV → List (Nat × Opnd)
  | 0, x, y => laneMoves x y
  | fuel + 1, .vec a, .vec b | fuel + 1, .agg a, .agg b =>
    (a.toList.zip b.toList).flatMap fun (x, y) => phiMovesF fuel x y
  | _, x, y => laneMoves x y

def phiMoves (x y : RV) : List (Nat × Opnd) := phiMovesF 6 x y

def edge (e : Env) (from_ to : String) : LM Edge := do
  let some tgt := e.labels.get? to | throw s!"unknown label {to}"
  let mut moves : List (Nat × Opnd) := []
  for i in e.f.blocks[tgt]!.instrs do
    if let .phi inc := i.op then
      let some (v, _) := inc.find? (·.2 == from_) | throw s!"phi without an incoming value from {from_}"
      moves := moves ++ phiMoves (← lookup e (i.res.getD "") i.ty) (← value e v)
  return ⟨tgt, moves⟩

def term (e : Env) (label : String) (i : Instr) : LM (List (Cond × Edge)) := do
  modify fun s => { s with line := i.line, fl := [] }
  match i.op with
  | .br l => return [(.lit true, ← edge e label l)]
  | .condbr c t f =>
    if t == f then return [(.lit true, ← edge e label t)]
    let cd ← cond e 8 c
    return [(cd, ← edge e label t), (.not cd, ← edge e label f)]
  | .switch v d cases =>
    match ← value e v with
    | .int w o =>
      let mut out := []; let mut dflt : Cond := .lit true
      for (c, l) in cases do
        let k := Opnd.k (canonU w c)
        out := out ++ [(Cond.cmp .eq w o k, ← edge e label l)]
        dflt := .and dflt (.cmp .ne w o k)
      return out ++ [(dflt, ← edge e label d)]
    | _ =>
      let mut out := [(Cond.lit true, ← edge e label d)]
      for (_, l) in cases do out := out ++ [(.lit true, ← edge e label l)]
      return out
  | _ => return []

def computeRoots (m : Module) (f : Function) (k : KernelInfo) : Std.HashMap String (Option Nat) :=
  Id.run do
  let mut r : Std.HashMap String (Option Nat) := {}
  for h : idx in [0:f.params.length] do
    let p := f.params[idx]
    if p.ty matches .ptr _ _ then
      let isBuf := (k.args[idx]?).map (·.kind == .buffer) |>.getD false
      r := r.insert p.name (if isBuf then some idx else none)
  let rec ofVal (r : Std.HashMap String (Option Nat)) (fuel : Nat) : Value → Option (Option Nat)
    | .local n _ => r.get? n
    | .cexpr _ (.gep _ _ b _) => if fuel = 0 then some none else ofVal r (fuel - 1) b
    | .cexpr _ (.cast op v) =>
      if fuel = 0 then some none
      else match IR.Lower.parseCastOp? op with
        | some .bitcast | some .addrspacecast => ofVal r (fuel - 1) v
        | _ => some none
    | _ => some none
  let merge : Option (Option Nat) → Option (Option Nat) → Option (Option Nat)
    | none, x | x, none => x
    | some a, some b => if a == b then some a else some none
  let mut converged := false
  for _ in [0:64] do
    let mut changed := false
    for b in f.blocks do
      for i in b.instrs do
        if let (some n, .ptr _ _) := (i.res, m.resolve i.ty) then
          let new : Option (Option Nat) := match i.op with
            | .gep _ base _ => ofVal r 8 base
            | .cast .bitcast v _ | .cast .addrspacecast v _ | .freeze v => ofVal r 8 v
            | .phi inc => inc.foldl (fun acc (v, _) => merge acc (ofVal r 8 v)) none
            | .select _ a b' => merge (ofVal r 8 a) (ofVal r 8 b')
            | _ => some none
          if let some x := new then
            let x := match r.get? n with | some old => if old == x then x else none | none => x
            if r.get? n != some x then r := r.insert n x; changed := true
    if !changed then converged := true; break
  if !converged then
    for b in f.blocks do
      for i in b.instrs do
        if let (some n, .ptr _ _) := (i.res, m.resolve i.ty) then r := r.insert n none
  return r

/-! ### Shared CFG helpers, loop counters, dominators, and alloca analysis -/

def succs (i : Instr) : List String := IR.CFG.termTargets i.op

private def cfgSuccs (f : Function) (labels : Std.HashMap String Nat) : Array (List Nat) :=
  f.blocks.map fun b => ((b.instrs.back?.map succs).getD []).filterMap labels.get?

private def cfgPreds (succ : Array (List Nat)) : Array (List Nat) := Id.run do
  let mut pred : Array (List Nat) := Array.replicate succ.size []
  for h : b in [0:succ.size] do
    for t in succ[b] do pred := pred.modify t (b :: ·)
  return pred

/-- Bounded BFS reachability from `starts` along `succ`. -/
private def cfgReach (succ : Array (List Nat)) (starts : List Nat) : Array Bool := Id.run do
  let n := succ.size
  let mut seen := Array.replicate n false
  let mut work : List Nat := []
  for y in starts do
    if !seen.getD y true then seen := seen.setIfInBounds y true; work := y :: work
  for _ in [0:n] do
    match work with
    | [] => break
    | x :: rest =>
      work := rest
      for y in succ.getD x [] do
        if !seen.getD y true then seen := seen.setIfInBounds y true; work := y :: work
  return seen

def opLocals : Op → List String
  | .bin _ a b | .icmp _ a b => [a, b].filterMap fun | .local n _ => some n | _ => none
  | .cast _ (.local n _) _ => [n]
  | _ => []

def ivPhis (f : Function) (defs : Std.HashMap String Instr) (labels : Std.HashMap String Nat)
    (succ : Array (List Nat)) (pred : Array (List Nat)) : Std.HashMap String Bool := Id.run do
  let n := f.blocks.size
  let blockOf : Std.HashMap String Nat := Id.run do
    let mut m := {}
    for h : b in [0:n] do
      for i in f.blocks[b].instrs do if let some r := i.res then m := m.insert r b
    return m
  let nedges := succ.foldl (fun a l => a + l.length) 0
  let mut out : Std.HashMap String Bool := {}
  for h : hb in [0:n] do
    let fwd := cfgReach succ [hb]
    for i in f.blocks[hb].instrs do
      let .phi inc := i.op | continue
      let some name := i.res | continue
      let back := inc.filter fun (_, p) => (labels.get? p).any (fwd.getD · false)
      if back.isEmpty then continue
      let mut body := (Array.replicate n false).setIfInBounds hb true
      let mut todo := back.filterMap fun (_, p) => labels.get? p
      for _ in [0:todo.length + nedges] do
        match todo with
        | [] => break
        | x :: rest =>
          todo := rest
          if body.getD x true || !fwd.getD x false then continue
          body := body.setIfInBounds x true
          todo := pred.getD x [] ++ todo
      let inv : Value → Bool
        | .local v _ => (blockOf.get? v).map (fun b => !body.getD b false) |>.getD true
        | _ => true
      let step? : Value → Option (String × Value × Bool)
        | .local v _ => (defs.get? v).bind fun d => match d.op with
          | .bin .add (.local a _) b =>
            if a == name && inv b then some (v, b, false)
            else match b with
              | .local b' _ => if b' == name && inv (.local a .void) then some (v, .local a .void, false) else none
              | _ => none
          | .bin .add a (.local b _) => if b == name && inv a then some (v, a, false) else none
          | .bin .sub (.local a _) b => if a == name && inv b then some (v, b, true) else none
          | _ => none
        | _ => none
      let stepsOpt := back.map fun (v, _) => step? v
      if stepsOpt.any (·.isNone) then continue
      let steps := stepsOpt.filterMap id
      let first := steps.head!
      let key : Value → String | .local v _ => v | .int _ c => s!"#{c}" | _ => "?"
      if steps.any fun (_, b, neg) => neg != first.2.2 || key b != key first.2.1 || key b == "?" then
        continue
      let mut byFlag : Option Bool := none
      for (v, _, _) in steps do
        if byFlag.isNone then
          let fl := ((defs.get? v).map (·.flags)).getD []
          if fl.contains "nsw" then byFlag := some true
          else if fl.contains "nuw" then byFlag := some false
      let names := name :: steps.map (·.1)
      let signed := byFlag.getD <| Id.run do
        for hb' : b in [0:n] do
          if !body.getD b false then continue
          for j in f.blocks[b].instrs do
            if (opLocals j.op).any names.contains then
              match j.op with
              | .cast .sext _ _ => return true
              | .icmp p _ _ => if (predOf p).signed then return true
              | _ => pure ()
        return false
      out := out.insert name signed
  return out

structure Lowered where
  prog : Prog
  lines : Array (Array Nat)
  flags : Array (Array (List String))
  accs : Array AccInfo
  keyOf : Array (Nat × String)
  data : Array Nat
  demandedGuards : Array DemandedSite := #[]
  deriving Inhabited

def emitPost (i : Ins) : LM Unit := modify fun s => { s with post := s.post.push i }

def ringPost (op : ROp) (a b : Opnd) : LM Opnd := do
  match a, b with
  | .k x, .k y => return .k (op.f x y)
  | _, _ => let d ← newReg; emitPost (.ring op d a b); return .r d

def anchPost (op : AOp) (a b : Opnd) : LM Opnd := do
  match a, b with
  | .k x, .k y => return .k (op.f 64 x y 0)
  | _, _ => let d ← newReg; emitPost (.anch op d 64 a b); return .r d

def recordedPrelude (ctx : Ctx) : LM Unit := do
  let mut lids : Array Opnd := #[]
  let mut tptgVals : Array Opnd := #[]
  let mut anyUneven := false
  for ax in [0:3] do
    let a := axes[ax]!
    let tptg := ctx.tptg.getD ax 1; let tgpg := ctx.tgpg.getD ax 1; let tpg := ctx.tpg.getD ax 1
    let uneven := tptg > 1 && tpg % tptg != 0
    if uneven then anyUneven := true
    let tgid := Opnd.r (← source s!"tgid.{a}" 0 (tgpg - 1 : Int))
    let lid := Opnd.r (← source s!"lid.{a}" 0 (tptg - 1 : Int))
    let tid ← ringPost .add (← ringPost .mul tgid (.k tptg)) lid
    emitPost (.assume (.cmp .ult 64 tid (.k tpg)))
    lids := lids.push lid
    let tptgVal : Opnd ← if uneven then pure (Opnd.r (← source s!"tptg.{a}" 1 (tptg : Int) true))
      else pure (.k tptg)
    tptgVals := tptgVals.push tptgVal
    for (k, v) in [("tgid", tgid), ("lid", lid), ("tid", tid), ("tptg", tptgVal),
                   ("tgpg", .k tgpg), ("tpg", .k tpg), ("dtptg", tptgVal), ("dtgpg", .k tgpg),
                   ("gsize", .k tpg)] do
      modify fun s => { s with builtins := s.builtins.insert s!"{k}.{a}" v }
  let t0 := ctx.tptg.getD 0 1; let t1 := ctx.tptg.getD 1 1; let t2 := ctx.tptg.getD 2 1
  let total := t0 * t1 * t2
  let yz ← if t2 == 1 then pure lids[1]!
    else if t1 == 1 then pure lids[2]!
    else ringPost .add lids[1]! (← ringPost .mul tptgVals[1]! lids[2]!)
  let lindex ← if t1 == 1 && t2 == 1 then pure lids[0]!
    else ringPost .add lids[0]! (← ringPost .mul tptgVals[0]! yz)
  let sgptgVal : Opnd ← if anyUneven then pure (Opnd.r (← source "sgptg.x" 1 ((total + 31) / 32 : Int) true))
    else pure (.k ((total + 31) / 32))
  let qgptgVal : Opnd ← if anyUneven then pure (Opnd.r (← source "qgptg.x" 1 ((total + 3) / 4 : Int) true))
    else pure (.k ((total + 3) / 4))
  for (k, v) in [("lindex", lindex), ("lane", ← anchPost .urem lindex (.k 32)),
                 ("sgid", ← anchPost .udiv lindex (.k 32)), ("qlane", ← anchPost .urem lindex (.k 4)),
                 ("qgid", ← anchPost .udiv lindex (.k 4)), ("tpsg", .k 32), ("tew", .k 32),
                 ("sgptg", sgptgVal), ("qgptg", qgptgVal), ("dsgptg", sgptgVal), ("dqgptg", qgptgVal)] do
    modify fun s => { s with builtins := s.builtins.insert s!"{k}.x" v }

def freeAssumes : LM Unit := do
  let bs := (← get).builtins
  for a in axes do
    let g (k : String) := bs.get? s!"{k}.{a}"
    if let (some lid, some tptg) := (g "lid", g "tptg") then emitPost (.assume (.cmp .ult 64 lid tptg))
    if let (some tgid, some tgpg) := (g "tgid", g "tgpg") then emitPost (.assume (.cmp .ult 64 tgid tgpg))
    if let (some tid, some tpg) := (g "tid", g "tpg") then emitPost (.assume (.cmp .ult 64 tid tpg))
    if let (some tgid, some dtptg) := (g "tgid", g "dtptg") then
      let prod ← ringPost .mul tgid dtptg
      emitPost (.assume (.cmp .ult 64 prod (.k (2 ^ 32))))
      if let (some tid, some lid) := (g "tid", g "lid") then
        emitPost (.assume (.cmp .eq 64 tid (← ringPost .add prod lid)))

def computeDoms (succ pred : Array (List Nat)) : Array Nat := Id.run do
  let n := succ.size
  if n == 0 then return #[]
  let reach := cfgReach succ [0]
  let allMask : Nat := (1 <<< n) - 1
  let mut dom : Array Nat := Array.replicate n 0
  for b in [0:n] do
    if b == 0 then dom := dom.setIfInBounds 0 1
    else if reach.getD b false then dom := dom.setIfInBounds b allMask
  for _ in [0:n] do
    let mut changed := false
    for b in [1:n] do
      if !reach.getD b false then continue
      let mut inter := allMask
      for p in pred.getD b [] do
        if reach.getD p false then inter := inter &&& dom.getD p 0
      let nd := inter ||| (1 <<< b)
      if nd != dom.getD b 0 then dom := dom.setIfInBounds b nd; changed := true
    if !changed then break
  return dom

def dominates (doms : Array Nat) (d b : Nat) : Bool :=
  ((doms.getD b 0) >>> d) &&& 1 == 1

def analyzeAllocas (f : Function) (L : AIRLean.Sem.Layout) (succ : Array (List Nat)) :
    Std.HashMap (String × Int) Nat × Std.HashSet String × Std.HashSet String := Id.run do
  let mut slotOf : Std.HashMap String (String × Option Int) := {}
  for b in f.blocks do
    for i in b.instrs do
      if let (some r, .alloca _ _ _) := (i.res, i.op) then slotOf := slotOf.insert r (r, some 0)
  let gepConstOff (src : Ty) (idx : List Value) : Option Int :=
    match IR.EvalDomain.planGep L src idx.length (constIdxOf idx) with
    | .error _ => none
    | .ok (steps, _) =>
      IR.EvalDomain.evalGepM
        { zero := some (0 : Int),
          addConst := fun acc off => some (acc + off),
          addScaled := fun acc k sz => some (acc + k * sz) }
        (constIdxOf idx) steps
  let totalIns := f.blocks.foldl (fun acc b => acc + b.instrs.size) 0
  for _ in [0:totalIns + 1] do
    let mut changed := false
    for b in f.blocks do
      for i in b.instrs do
        if let some r := i.res then
          let derived : Option (String × Option Int) := match i.op with
            | .gep src (.local bn _) idx =>
              (slotOf.get? bn).map fun (s, bo) =>
                match bo, gepConstOff src idx with
                | some b0, some d0 => (s, some (b0 + d0)) | _, _ => (s, none)
            | .cast .bitcast (.local bn _) _ | .cast .addrspacecast (.local bn _) _
            | .freeze (.local bn _) => slotOf.get? bn
            | _ => none
          if let some x := derived then
            if slotOf.get? r != some x then slotOf := slotOf.insert r x; changed := true
    if !changed then break
  let mut escaping : Std.HashSet String := {}
  let mut written : Std.HashSet String := {}
  let mut dynWritten : Std.HashSet String := {}
  let mut slotStores : Std.HashMap String (Array (Int × Nat × Nat)) := {}
  let markEsc (v : Value) (esc wr : Std.HashSet String) :=
    match v with
    | .local vn _ => match slotOf.get? vn with
      | some (s, _) => (esc.insert s, wr.insert s) | none => (esc, wr)
    | _ => (esc, wr)
  for h : bi in [0:f.blocks.size] do
    for i in f.blocks[bi].instrs do
      match i.op with
      | .select _ a b' =>
        for v in [a, b'] do let (e', w') := markEsc v escaping written; escaping := e'; written := w'
      | .phi inc =>
        for (v, _) in inc do let (e', w') := markEsc v escaping written; escaping := e'; written := w'
      | .store v p _ =>
        let (e', w') := markEsc v escaping written; escaping := e'; written := w'
        if let .local pn _ := p then
          if let some (s, off?) := slotOf.get? pn then
            written := written.insert s
            match off?, L.info v.ty with
            | some off, .ok ti =>
              if ti.size > 0 then
                slotStores := slotStores.insert s ((slotStores.getD s #[]).push (off, ti.size, bi))
              else dynWritten := dynWritten.insert s
            | _, _ => dynWritten := dynWritten.insert s
      | .atomicrmw _ p _ _ | .cmpxchg p _ _ _ _ _ =>
        if let .local pn _ := p then
          if let some (s, _) := slotOf.get? pn then
            written := written.insert s; dynWritten := dynWritten.insert s
      | .call callee _ args _ =>
        if !isSkipCall callee then
          for a in args do let (e', w') := markEsc a escaping written; escaping := e'; written := w'
      | _ => pure ()
  let inCycle (start : Nat) : Bool := (cfgReach succ (succ.getD start [])).getD start false
  let mut single : Std.HashMap (String × Int) Nat := {}
  for (s, stores) in slotStores.toList do
    if escaping.contains s || dynWritten.contains s then continue
    for hi : i in [0:stores.size] do
      let (off, sz, bi) := stores[i]
      let mut overlaps := false
      for hj : j in [0:stores.size] do
        if i != j then
          let (off2, sz2, _) := stores[j]
          if off < off2 + sz2 && off2 < off + sz then overlaps := true; break
      if !overlaps && !inCycle bi then single := single.insert (s, off) bi
  return (single, escaping, written)

def lowerKernel (m : Module) (kname : String) (ctx : Ctx) : Except String Lowered := do
  let some f := m.function? kname | throw s!"no function {kname}"
  let some k := m.kernels.find? (·.name == kname) | throw s!"no kernel metadata for {kname}"
  if f.blocks.isEmpty then throw "declaration only"
  let mut defs : Std.HashMap String Instr := {}
  let mut labels : Std.HashMap String Nat := {}
  for h : bi in [0:f.blocks.size] do
    let b := f.blocks[bi]
    labels := labels.insert b.label bi
    for i in b.instrs do if let some r := i.res then defs := defs.insert r i
  let L := AIRLean.Sem.Layout.ofModule m
  let succ := cfgSuccs f labels
  let pred := cfgPreds succ
  let doms := computeDoms succ pred
  let (singleStoreSlots, escapingSlots, writtenSlots) := analyzeAllocas f L succ
  let e : Env := { m, f, k, ctx, defs, labels, roots := computeRoots m f k,
                   L, ivs := ivPhis f defs labels succ pred,
                   singleStoreSlots, escapingSlots, writtenSlots, doms }
  let n := f.blocks.size
  let go : LM (Array (List (Cond × Edge))) := do
    if ctx.recorded then recordedPrelude ctx
    let mut terms := #[]
    for h : bi in [0:n] do
      let b := f.blocks[bi]
      modify fun s =>
        let kept := if bi == 0 then {} else
          s.singleSlotMem.fold (fun acc k v =>
            match e.singleStoreSlots.get? k with
            | some sb => if sb != bi && dominates e.doms sb bi then acc.insert k v else acc
            | none => acc) {}
        { s with cur := bi, slotMem := kept }
      for i in b.instrs.pop do instr e i
      match b.instrs.back? with
      | some t => terms := terms.push (← term e b.label t)
      | none => terms := terms.push []
    if !ctx.recorded then freeAssumes
    return terms
  let init : LS := { blocks := Array.replicate n #[], lines := Array.replicate n #[],
                     flags := Array.replicate n #[] }
  let (terms, s) ← go.run init
  let pre := s.pre ++ s.post
  let blocks := s.blocks.modify 0 (pre ++ ·)
  let lines := s.lines.modify 0 (Array.replicate pre.size 0 ++ ·)
  let flags := s.flags.modify 0 (Array.replicate pre.size [] ++ ·)
  let blks := (blocks.zip terms).map fun (ins, t) => ({ ins, term := t } : Blk)
  return { prog := { blocks := blks, nregs := s.nregs }, lines, flags, accs := s.accs,
           keyOf := s.keyOf, data := s.data, demandedGuards := s.demandedGuards }

end AIRLean.Overflow
