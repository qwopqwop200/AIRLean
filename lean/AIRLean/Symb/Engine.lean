import Lean.Data.Json
import AIRLean.Symb.SVal
import AIRLean.Symb.Enum
import AIRLean.Sem.Concrete
import AIRLean.Sem.Eval
import AIRLean.IR.CFG
import AIRLean.IR.EvalDomainDefs

/-!
# Stage C symbolic executor: state, solver, checks, memory, casts, and threads (`Symb.Search`)

Runs one symbolic thread (`tg0`..`lid2`) over the kernel IR, checking memory accesses (`access`),
poison propagation (`poisonUse`), private allocas (`AMem`), and path-condition interval narrowing.
-/

namespace AIRLean.Symb.Search
open AIRLean.IR AIRLean.Sem AIRLean.Sem.Eval
open Lean (Json)

def ALLOCA_UID0 : Nat := 1 <<< 20
def POISON_CAP : Nat := 24
def WORK_PER_S : Nat := 1000000000
def STEP_WORK : Nat := 45000
def WALL_CAP : Nat := 4
def SIMD : Nat := 32
def PTR_CENTER : Nat := 2 ^ 39

structure Input where
  mod : Module
  kernel : String
  L : Layout
  ops : Ops Concrete.Priv
  ftz : Bool
  gv : String → Option Val
  mem : Mem
  names : Std.HashMap Nat String
  args : Array (Sum Val (String × Ty))
  case : Json
  info : Json
  caseIds : Std.HashMap Nat Nat
  sparse : Std.HashMap Nat Nat
  tgAllocs : Array Nat
  finder : Dim3 → IO (Except String Json)
  cadical : String
  dispatch : Json := Json.null

structure AInfo where
  size : Nat
  name : String
  data : ByteArray := .empty
  state : ByteArray := .empty
  base : Nat := 0
  deriving Inhabited

structure FnInfo where
  fn : Function
  labels : Std.HashMap String Nat
  nphi : Array Nat
  succ : Array (Array Nat)
  preds : Array (Array Nat)
  body : Std.HashMap Nat (Std.HashSet Nat)
  headerOf : Std.HashMap Nat Nat
  defs : Std.HashMap String Instr
  deriving Inhabited

structure Frame where
  fi : Nat
  blk : Nat
  ip : Nat
  regs : Std.HashMap String (SV × Poi)
  retDst : Option String
  iters : Std.HashMap (Nat × Nat) Nat := {}
  allocs : Array Nat := #[]
  deriving Inhabited

structure Cell where
  n : Nat
  lt : Ty
  v : SV
  p : Poi
  stamp : Nat
  deriving Inhabited

structure AMem where
  size : Nat
  cells : Std.HashMap Int Cell := {}
  fills : Array (Int × Int × Nat) := #[]
  name : String
  live : Bool := true
  deriving Inhabited

def AMem.cut (m : AMem) (lo hi : Int) : AMem := Id.run do
  let mut cells := m.cells
  for (o, c) in m.cells.toList do
    if o < hi && o + c.n > lo then cells := cells.erase o
  let mut nf := #[]
  for (a, b, v) in m.fills do
    if b ≤ lo || a ≥ hi then nf := nf.push (a, b, v)
    else
      if a < lo then nf := nf.push (a, lo, v)
      if b > hi then nf := nf.push (hi, b, v)
  return { m with cells, fills := nf }

structure St where
  frames : Array Frame := #[]
  pc : Array Tm := #[]
  mem : Std.HashMap Nat AMem := {}
  steps : Nat := 0
  pcDd : Bool := false
  nextUid : Nat := ALLOCA_UID0
  known : Std.HashMap Tm Bool := {}
  model : Option Model := none
  bounds : Std.HashMap Tm (Nat × Nat) := {}
  deriving Inhabited

structure Cand where
  kind : String
  line : Nat
  msg : String
  formula : Tm
  dd : Bool
  region : Option String
  useLine : Nat := 0
  deriving Inhabited

inductive SymDesc where
  | bytes (idx off bits : Nat) | bufLen (idx : Nat) | tgmem (idx : Nat)
  | grid (axis : Nat) | tptg (axis : Nat)
  deriving BEq, Inhabited, Repr

structure Spec where
  names : Array String
  descs : Array SymDesc
  V : Array Tm
  pre : Option Tm := none
  fixed : Array (String × Nat) := #[]
  sub : Array (Nat × Tm) := #[]
  deriving Inhabited

structure Eng where
  tab : Tab := {}
  sym : Option Spec := none
  symSize : Std.HashMap Nat Tm := {}
  solver : Solver
  asserted : Array Tm := #[]
  base : Array Tm := #[]
  cands : Array ((String × Nat) × Array Cand) := #[]
  incomplete : Array (String × Nat) := #[]
  stats : Array (String × Nat) := #[]
  ids : Nat := 0
  exploring : Bool := false
  st : St := {}
  stack : Array St := #[]
  noFork : Bool := false
  tgVars : Array (Nat × Nat) := #[]
  lidVars : Array (Nat × Nat) := #[]
  loopVars : Array Nat := #[]
  bi3 : Std.HashMap String (Array SV) := {}
  bi1 : Std.HashMap String SV := {}
  lane : SV := .i 0
  ipdoms : Std.HashMap Nat (Array (Option Nat)) := {}
  ranges : Std.HashMap (Nat × Nat) (Option (Nat × Nat)) := {}
  stamps : Nat := 0
  paths : Nat := 0
  narrow : Std.HashMap String (Std.HashSet String) := {}
  modelPool : Array Model := #[]
  coveredBlocks : Std.HashSet (Nat × Nat) := {}

structure Ctx where
  inp : Input
  fis : Array FnInfo
  fnIdx : Std.HashMap String Nat
  t0 : Nat
  workLimit : Nat
  wallMs : Nat
  wallS : String
  unroll : Nat := 64
  maxPathSteps : Nat := 3000000
  maxPaths : Nat := 20000
  maxCands : Nat := 4
  concOk : Std.HashMap Nat Bool
  allocs : Std.HashMap Nat AInfo
  nAllocs : Nat
  codec : GroupEval.Codec
  dump : Option String := none
  bytesIdx : Std.HashMap Nat Nat := {}

inductive Exc where | abort (why : String) | budget (why : String) | noMerge | needFork deriving Inhabited

abbrev EM := ReaderT Ctx (ExceptT Exc (StateRefT Eng IO))

def abort {α : Type} (why : String) : EM α := throw (.abort why)

/-! ## Bookkeeping -/

@[inline] def tm {α : Type} (x : TM α) : EM α := modifyGet fun e =>
  let t := e.tab; let e := { e with tab := {} }; let (a, t) := x.run t; (a, { e with tab := t })

def bump (xs : Array (String × Nat)) (k : String) (n : Nat) : Array (String × Nat) :=
  match xs.findIdx? (·.1 == k) with
  | some i => xs.modify i fun (k, v) => (k, v + n) | none => xs.push (k, n)

def stat (k : String) (n : Nat := 1) : EM Unit := modify fun e => { e with stats := bump e.stats k n }
def newStamp : EM Nat := modifyGet fun e => (e.stamps, { e with stamps := e.stamps + 1 })
def mark (why : String) : EM Unit := modify fun e => { e with incomplete := bump e.incomplete why 1 }

def work : EM Nat := do
  let e ← get
  return e.solver.work + STEP_WORK * (((e.stats.find? (·.1 == "steps")).map (·.2)).getD 0)

def checkBudget : EM Unit := do
  let c ← read
  if (← work) > c.workLimit then throw (.budget "work budget")
  if (← IO.monoMsNow) - c.t0 > c.wallMs then throw (.budget s!"wall-clock cap ({c.wallS} s)")

@[inline] def modSt (f : St → St) : EM Unit := modify fun e =>
  let s := e.st; let e := { e with st := default }; { e with st := f s }

def getSt : EM St := do return (← get).st
def setSt (s : St) : EM Unit := modify fun e => { e with st := s }
def topFrame : EM Frame := do return (← getSt).frames.back!
@[inline] def modFrame (f : Frame → Frame) : EM Unit := modSt fun s => { s with frames := s.frames.modify (s.frames.size - 1) f }
def setReg (r : String) (v : SV × Poi) : EM Unit := modFrame fun fr => { fr with regs := fr.regs.insert r v }

def freshInt (w : Nat) (tag : String := "d") (dd : Bool := true) : EM SV := do
  let n ← modifyGet fun e => (e.ids, { e with ids := e.ids + 1 })
  return .s ⟨← tm (var s!"{tag}!{n}" w), w, 0, mask w, dd⟩

def tySize (L : Layout) (t : Ty) : Nat := ((L.info t).toOption.map (·.size)).getD 0
def tyAlloc (L : Layout) (t : Ty) : Nat := ((L.info t).toOption.map (·.alloc)).getD 0

private def freshAux (fuel : Nat) (t : Ty) (dd : Bool) (tag : String) : EM SV := do
  let fuel + 1 := fuel | abort "type nesting depth exceeded"
  match (← read).inp.L.resolve t with
  | .int w => freshInt w tag dd
  | .float _ => pure (.fs dd)
  | .ptr .. => pure (.pu "pointer value from unknown data")
  | .vec n e | .arr n e =>
    let mut out := #[]
    for _ in [0:n] do out := out.push (← freshAux fuel e dd tag)
    pure (.t out)
  | .struct fs _ => .t <$> fs.toArray.mapM fun f => freshAux fuel f dd tag
  | .void => pure .none
  | t => abort s!"fresh value of type {repr t}"

def fresh (t : Ty) (dd : Bool := true) (tag : String := "d") : EM SV := freshAux 1024 t dd tag

/-! ## Size mode's parameters (`Spec`) -/

def bitLen (n : Nat) : Nat := if n == 0 then 0 else Nat.log2 n + 1

def Tab.upper (t : Tab) (e : Tm) (his : Std.HashMap Nat Nat) : Nat := Id.run do
  let .node root := e.a | return e.cv?.getD 0
  let mut ub : Std.HashMap Nat Nat := {}
  for i in t.cone #[e] do
    let n := t.nodes[i]!; let m := mask n.w
    let g : Arg → Nat | .node j => ub.getD j 0 | .imm v => v
    let c : Option Nat := match n.b with | .imm v => some v | _ => none
    let (a0, a1) := (g n.a, g n.b)
    let r := match n.op with
      | .const v => v | .var => his.getD i m | .add => a0 + a1 | .mul => a0 * a1
      | .shl => if a1 < n.w then a0 <<< a1 else m
      | .udiv => match c with | some c => if c != 0 then a0 / c else m | none => m
      | .urem => match c with | some c => if c != 0 then min a0 (c - 1) else a0 | none => a0
      | .lshr => match c with | some c => a0 >>> c | none => a0
      | .and => min a0 a1 | .or | .xor => 2 ^ bitLen (max a0 a1) - 1
      | .zext => a0 | .extract lo => a0 >>> lo | .ite => max a0 a1 | _ => m
    ub := ub.insert i (min r m)
  return ub.getD root 0

def Spec.inputs (sp : Spec) (t : Tab) : Array Nat := sp.V.map fun v => match v.a with
  | .node i => let n := t.nodes[i]!; if n.op == .var then i else match n.a with | .node j => j | .imm _ => i
  | .imm _ => 0

def Spec.constraints (sp : Spec) : TM (Array Tm) := do
  let mut cs := #[]
  for (d, v) in sp.descs.zip sp.V do
    match d with
    | .bytes _ _ bits => cs := cs.push (← ultT v (Tm.c (2 ^ bits) 64))
    | .grid _ | .tptg _ => cs := cs.push (← ugeT v (Tm.c 1 64)) |>.push (← ultT v (Tm.c (2 ^ 32) 64))
    | .bufLen _ => cs := cs.push (← uleT v (Tm.c (2 ^ 40) 64))
    | .tgmem _ => cs := cs.push (← uleT v (Tm.c (2 ^ 20) 64))
  if let some p := sp.pre then cs := cs.push p
  for (n, val) in sp.fixed do
    if let some i := sp.names.findIdx? (· == n) then cs := cs.push (← eqT sp.V[i]! (Tm.c val 64))
  if !sp.sub.isEmpty then cs ← cs.mapM (substitute · (Std.HashMap.ofList sp.sub.toList))
  return cs

def Spec.launch (sp : Spec) (isGrid : Bool) (axis dflt : Nat) : TM SV := do
  for (d, i) in sp.descs.zipIdx do
    if match d with | .grid a => isGrid && a == axis | .tptg a => !isGrid && a == axis | _ => false then
      if let some (_, v) := sp.fixed.find? (·.1 == sp.names[i]!) then return .i (v % 2 ^ 32)
      let e ← extractT 31 0 sp.V[i]!
      return .s ⟨e, 32, 0, (← get).upper e {}, false⟩
  return .i dflt

def symValues (m : Model) : EM (Array (String × Nat)) := do
  let e ← get
  let some sp := e.sym | return #[]
  return sp.names.zip (sp.V.map fun v => e.tab.value (m.getD · 0) v)

def fieldLoad (sp : Spec) (idx : Nat) (off : SV) (t : Ty) : EM (Option SV) := do
  let fields := (sp.descs.zip sp.V).filterMap fun (d, v) => match d with | .bytes i o b => if i == idx then some (o, b, v) else none | _ => none
  match off with
  | .s _ => if fields.isEmpty then pure none else some <$> fresh t
  | _ =>
    let L := (← read).inp.L; let (n, o') := (tySize L t, off.iv)
    for (o, bits, v) in fields do
      if o' == o && (match L.resolve t with | .int b => b == bits | _ => false) then
        let e ← tm (extractT (bits - 1) 0 v)
        return some (.s ⟨e, bits, 0, (← get).tab.upper e {}, false⟩)
      if o' < o + bits / 8 && o < o' + n then return some (← fresh t)
    return none

private def zeroOfAux : Nat → Layout → Ty → SV
  | 0, _, _ => .none
  | fuel + 1, L, t => match L.resolve t with
    | .int _ => .i 0 | .float k => .f k 0 | .ptr .. => .p 0 (.i 0)
    | .vec n e | .arr n e => .t (Array.replicate n (zeroOfAux fuel L e))
    | .struct fs _ => .t (fs.toArray.map (zeroOfAux fuel L)) | _ => .none

def zeroOf (L : Layout) (t : Ty) : SV := zeroOfAux 1024 L t
def hex (n : Nat) : String := String.ofList (Nat.toDigits 16 n)

def ptrOfInt (nAllocs : Nat) (p : Nat) : SV :=
  if p == 0 then .p 0 (.i 0) else
  let uid := p >>> 40
  if nAllocs ≤ uid && uid < ALLOCA_UID0 then .pu s!"invalid address 0x{hex p}"
  else .p uid (.i (toU ((p : Int) - (uid * 2 ^ 40 + PTR_CENTER)) 64))

private def fromValAux : Nat → Layout → Nat → Val → SV × Bool
  | 0, _, _, _ => (.none, false)
  | fuel + 1, L, nAllocs, v => match v with
    | .int _ b => (.i b.toNat, false) | .wide w lo hi => (.i (wideToNat w lo hi), false) | .flt k b => (.f k b, false)
    | .ptr _ p =>
      if p.alloc == 0 then (ptrOfInt nAllocs (toU p.off 64), false)
      else if nAllocs ≤ p.alloc && p.alloc < ALLOCA_UID0 then (.pu "invalid address", false)
      else (.p p.alloc (.i (toU p.off 64)), false)
    | .poison t | .undef t => (zeroOf L t, true)
    | .vec es | .agg es => let ps := es.map (fromValAux fuel L nAllocs); (.t (ps.map (·.1)), ps.any (·.2))

def fromVal (L : Layout) (nAllocs : Nat) (v : Val) : SV := (fromValAux 1024 L nAllocs v).1

def fromValM (L : Layout) (nAllocs : Nat) (v : Val) : EM SV := do
  let (sv, hitPU) := fromValAux 1024 L nAllocs v
  if hitPU then mark "concretized-poison-undef"
  return sv

private def toValTAux : Nat → Layout → Ty → SV → Option Val
  | 0, _, _, _ => none
  | fuel + 1, L, t, v => match L.resolve t, v with
    | .vec _ e, .t es => (es.mapM (toValTAux fuel L e)).map .vec
    | .arr _ e, .t es => (es.mapM (toValTAux fuel L e)).map .agg
    | .struct fs _, .t es =>
      if fs.length != es.size then none else ((fs.toArray.zip es).mapM fun (f, x) => toValTAux fuel L f x).map .agg
    | .ptr _ as, .p uid (.i off) => if uid < ALLOCA_UID0 then some (.ptr as ⟨uid, sextInt off 64⟩) else none
    | .int w, .i n => if w ≤ 64 then some (.int w (UInt64.ofNat n)) else if okWide w then some (wideOfNat w n) else none
    | .float k, .f _ b => some (.flt k b)
    | _, _ => none

def toValT (L : Layout) (t : Ty) (v : SV) : Option Val := toValTAux 1024 L t v

private def flatAux : Nat → Layout → Ty → Nat → Array (Nat × Ty)
  | 0, _, t, off => #[(off, t)]
  | fuel + 1, L, t, off => match L.resolve t with
    | .vec n e => (List.range n).foldl (fun acc i => acc ++ flatAux fuel L e (off + i * tySize L e)) #[]
    | .arr n e => (List.range n).foldl (fun acc i => acc ++ flatAux fuel L e (off + i * tyAlloc L e)) #[]
    | .struct fs p => (fs.zip ((L.fieldOffsets fs p).toOption.getD [])).foldl (fun acc (f, o) => acc ++ flatAux fuel L f (off + o)) #[]
    | t => #[(off, t)]

def flat (L : Layout) (t : Ty) (off : Nat := 0) : Array (Nat × Ty) := flatAux 1024 L t off

private def flatValsAux : Nat → Layout → Ty → SV → Array SV
  | 0, _, _, v => #[v]
  | fuel + 1, L, t, v => match L.resolve t, v with
    | .vec _ e, .t es | .arr _ e, .t es => es.foldl (fun acc x => acc ++ flatValsAux fuel L e x) #[]
    | .struct fs _, .t es => (fs.toArray.zip es).foldl (fun acc (f, x) => acc ++ flatValsAux fuel L f x) #[]
    | _, v => #[v]

def flatVals (L : Layout) (t : Ty) (v : SV) : Array SV := flatValsAux 1024 L t v

private def unflatGoAux : Nat → Layout → Ty → Array SV → Nat → SV × Nat
  | 0, _, _, vs, i => (vs.getD i .none, i + 1)
  | fuel + 1, L, t, vs, i => match L.resolve t with
    | .vec n e | .arr n e => Id.run do
      let mut out := #[]; let mut i := i
      for _ in [0:n] do let (x, j) := unflatGoAux fuel L e vs i; out := out.push x; i := j
      return (.t out, i)
    | .struct fs _ => Id.run do
      let mut out := #[]; let mut i := i
      for f in fs do let (x, j) := unflatGoAux fuel L f vs i; out := out.push x; i := j
      return (.t out, i)
    | _ => (vs.getD i .none, i + 1)

def unflatGo (L : Layout) (t : Ty) (vs : Array SV) (i : Nat) : SV × Nat := unflatGoAux 1024 L t vs i
def unflat (L : Layout) (t : Ty) (vs : Array SV) : SV := (unflatGo L t vs 0).1

def leafKind : Ty → String × Nat
  | .int w => ("i", w)
  | .float k => (match k with | .half => "h" | .bfloat => "b" | .float => "f" | .double => "d", 0)
  | _ => ("p", 64)

/-! ## Control-flow graph -/

def buildFn (f : Function) : FnInfo := Id.run do
  let mut defs : Std.HashMap String Instr := {}
  for b in f.blocks do for i in b.instrs do if let some r := i.res then defs := defs.insert r i
  let labels := AIRLean.IR.CFG.labelIndex f
  let mut succ : Array (Array Nat) := #[]; let mut nphi : Array Nat := #[]
  for b in f.blocks do
    nphi := nphi.push (b.instrs.toList.takeWhile fun i => i.op matches IR.Op.phi _).length
    succ := succ.push (((b.instrs.back?.map fun i => AIRLean.IR.CFG.termTargets i.op).getD []).filterMap labels.get?).toArray
  let n := f.blocks.size
  let mut preds : Array (Array Nat) := Array.replicate n #[]
  for u in [0:n] do for v in succ[u]! do preds := preds.modify v (·.push u)
  let mut color : Array Nat := Array.replicate n 0; let mut back : Array (Nat × Nat) := #[]
  if n > 0 then
    color := color.set! 0 1; let mut stack : Array (Nat × Nat) := #[(0, 0)]
    while !stack.isEmpty do
      let (node, k) := stack.back!; let ss := succ[node]!
      if h : k < ss.size then
        stack := stack.set! (stack.size - 1) (node, k + 1)
        let nxt := ss[k]; let c := color[nxt]!
        if c == 0 then color := color.set! nxt 1; stack := stack.push (nxt, 0)
        else if c == 1 then back := back.push (node, nxt)
      else color := color.set! node 2; stack := stack.pop
  let mut bodies : Array (Nat × Std.HashSet Nat) := #[]
  for (u, h) in back do
    let idx := bodies.findIdx? (·.1 == h)
    let mut body := match idx with | some i => bodies[i]!.2 | none => ({} : Std.HashSet Nat).insert h
    let mut wl := #[u]
    while !wl.isEmpty do
      let x := wl.back!; wl := wl.pop
      if !body.contains x then body := body.insert x; wl := wl ++ preds[x]!
    bodies := match idx with | some i => bodies.set! i (h, body) | none => bodies.push (h, body)
  let mut headerOf : Std.HashMap Nat Nat := {}
  for (h, body) in bodies.toList.mergeSort fun a b => a.2.size ≥ b.2.size do
    for b in body do headerOf := headerOf.insert b h
  let bodyMap := bodies.foldl (fun m (h, body) => m.insert h body) ({} : Std.HashMap Nat (Std.HashSet Nat))
  return { fn := f, labels, nphi, succ, preds, body := bodyMap, headerOf, defs }

def ipdoms (fi : FnInfo) : Array (Option Nat) := AIRLean.IR.CFG.ipdoms fi.succ

def ipdom (fi blk : Nat) : EM (Option Nat) := do
  if let some a := (← get).ipdoms.get? fi then return a[blk]!
  let a := ipdoms (← read).fis[fi]!
  modify fun e => { e with ipdoms := e.ipdoms.insert fi a }
  return a[blk]!

/-! ## Solver -/

def sync (pc : Array Tm) : EM Unit := do
  let e ← get; let a := e.asserted; let n := min a.size pc.size; let mut k := 0
  while k < n && a[k]! == pc[k]! do k := k + 1
  let mut s := if a.size > k then e.solver.pop (a.size - k) else e.solver
  let mut a := a.extract 0 k
  for x in pc.extract k pc.size do s := s.push x; a := a.push x
  modify fun e => { e with solver := s, asserted := a }

inductive Res where | sat | unsat | unknown deriving BEq, Inhabited

def queryText (t : Tab) (cs : Array Tm) : String := Id.run do
  let (p, ins) := t.query cs
  let nm : Std.HashMap Nat Nat := Std.HashMap.ofList ins.toList
  let mut used : Std.HashSet String := {}
  let arg : Arg → String | .node i => toString i | .imm v => s!"#{v}"
  let mut out := ""
  for (n, k) in p.nodes.zipIdx do
    let line ← match n.op with
      | .var =>
        let raw := t.varName (nm.getD k 0)
        let mut name := String.ofList (raw.toList.map fun c => if c.isAlphanum || c == '_' || c == '.' then c else '_')
        if name.isEmpty then name := "v"
        while used.contains name do name := name ++ "_"
        used := used.insert name; pure s!"var {n.w} {name}"
      | .const v => pure s!"const {n.w} {v}" | .neg => pure s!"neg {n.w} {arg n.a}" | .not => pure s!"not {n.w} {arg n.a}"
      | .zext => pure s!"zext {n.w} {arg n.a}" | .sext => pure s!"sext {n.w} {arg n.a}"
      | .extract lo => pure s!"extract {n.w} {lo} {arg n.a}" | .ite => pure s!"ite {n.w} {arg n.c} {arg n.a} {arg n.b}"
      | op =>
        let opS := match op with
          | .add => "add" | .sub => "sub" | .mul => "mul" | .udiv => "udiv" | .urem => "urem"
          | .sdiv => "sdiv" | .srem => "srem" | .smod => "smod" | .and => "and" | .or => "or"
          | .xor => "xor" | .shl => "shl" | .lshr => "lshr" | .ashr => "ashr" | .concat => "concat"
          | .eq => "eq" | .ult => "ult" | .ule => "ule" | .slt => "slt" | _ => "sle"
        pure s!"{opS} {n.w} {arg n.a} {arg n.b}"
    out := out ++ line ++ "\n"
  return out ++ s!"goal {arg p.goal}\n"

initialize dumped : IO.Ref Nat ← IO.mkRef 0

def dumpQuery (dir : String) (cs : Array Tm) (r : Res) (ns : Nat) : EM Unit := do
  let n ← dumped.modifyGet fun n => (n, n + 1); let pid ← IO.Process.getPID
  let rs := match r with | .sat => "sat" | .unsat => "unsat" | .unknown => "unknown"
  let us := (ns + 500) / 1000; let frac := toString (us % 1000000)
  IO.FS.writeFile (System.FilePath.mk dir / s!"q{pid}-{n}.q")
    s!"# {rs} {us / 1000000}.{"".pushn '0' (6 - frac.length)}{frac}\n{queryText (← get).tab cs}"

def query (pc : Array Tm) (extra : Option Tm) : EM (Res × Option Model) := do
  if (← get).exploring then checkBudget
  sync pc; stat "queries"
  let e ← get; let t0 ← IO.monoNanosNow
  let (r, m, s) ← e.solver.check e.tab extra
  modify fun e => { e with solver := s }
  let res := match r with | .sat => Res.sat | .unsat => .unsat | .unknown => .unknown
  if let some dir := (← read).dump then
    dumpQuery dir (e.solver.cs ++ extra.toArray) res ((← IO.monoNanosNow) - t0)
  match r with
  | .sat => pure (.sat, some m) | .unsat => pure (.unsat, none) | .unknown => stat "unknown"; pure (.unknown, none)

def tabValue (m : Model) (c : Tm) : EM Nat := do return (← get).tab.value (m.getD · 0) c
def MODEL_POOL_CAP : Nat := 16

def satModel (c : Tm) : EM (Res × Option Model) := do
  let st ← getSt
  match st.known.get? c with | some false => return (.unsat, none) | some true => return (.sat, st.model) | none => pure ()
  if let some m := st.model then if (← tabValue m c) == 1 then stat "model-hits"; return (.sat, some m)
  for m in (← get).modelPool do
    if (← tabValue m c) == 1 then
      let mut allOk := true
      for p in st.pc do if (← tabValue m p) != 1 then allOk := false; break
      if allOk then stat "model-hits"; return (.sat, some m)
  let (r, m2) ← query st.pc (some c)
  if r == .unsat then modSt fun s => { s with known := s.known.insert c false }
  else if r == .sat then
    if st.model.isNone then modSt fun s => { s with model := m2 }
    if let some m := m2 then
      modify fun e => { e with modelPool := (if e.modelPool.size ≥ MODEL_POOL_CAP then e.modelPool.extract 1 e.modelPool.size else e.modelPool).push m }
  return (r, m2)

def feasible (c : Tm) : EM Bool := do
  let (r, _) ← satModel c
  if r == .unknown then mark "solver-unknown (branch)"; return true
  return r == .sat

def split (c : Tm) : EM (Bool × Bool × Option Model × Option Model) := do
  let (rt, mt) ← satModel c; let nc ← tm (notT c)
  if rt == .unsat then return (false, true, none, (← getSt).model)
  let (rf, mf) ← satModel nc
  if rt == .unknown then mark "solver-unknown (branch)"
  if rf == .unknown then mark "solver-unknown (branch)"
  if rf == .unsat then return (true, false, mt, none)
  return (true, true, mt, mf)

/-! ## Path-condition interval narrowing -/

def intersectBound (m : Std.HashMap Tm (Nat × Nat)) (t : Tm) (lo hi : Nat) : Std.HashMap Tm (Nat × Nat) :=
  let top := mask t.w; let (lo0, hi0) := m.getD t (0, top)
  let (nlo, nhi) := (max lo lo0, min (min hi top) hi0)
  if nlo ≤ nhi && (nlo > lo0 || nhi < hi0) then m.insert t (nlo, nhi) else m

def argTm (w : Nat) : Arg → Tm | .node i => ⟨w, .node i⟩ | .imm v => Tm.c v w

def isNonNegHint (tab : Tab) (m : Std.HashMap Tm (Nat × Nat)) (t : Tm) : Bool :=
  if t.w == 0 then true else
  let half := 2 ^ (t.w - 1)
  match t.cv? with
  | some v => v < half
  | none => (m.getD t (0, mask t.w)).2 < half || match t.node? with
    | some i => let n := tab.node! i; match n.op with | .zext => n.aw < t.w | .var => tab.varHi i < half | _ => false
    | none => false

def addBound (tab : Tab) (m : Std.HashMap Tm (Nat × Nat)) (t : Tm) (lo hi : Nat) (fuel : Nat := 8) :
    Std.HashMap Tm (Nat × Nat) :=
  match fuel with
  | 0 => m
  | fuel + 1 =>
    if lo > hi then m else
    let m := intersectBound m t lo hi
    match t.node? with
    | none => m
    | some i =>
      let n := tab.node! i
      match n.op with
      | .zext => addBound tab m (argTm n.aw n.a) lo (min hi (mask n.aw)) fuel
      | .sext => if n.aw > 0 && hi < 2 ^ (n.aw - 1) then addBound tab m (argTm n.aw n.a) lo hi fuel else m
      | .add =>
        let (a, b) := (argTm n.w n.a, argTm n.w n.b)
        match a.cv?, b.cv? with
        | none, some k => if k ≤ lo && hi ≤ mask n.w then addBound tab m a (lo - k) (hi - k) fuel else m
        | some k, none => if k ≤ lo && hi ≤ mask n.w then addBound tab m b (lo - k) (hi - k) fuel else m
        | _, _ => m
      | _ => m

private def addCmpBound (tab : Tab) (m : Std.HashMap Tm (Nat × Nat)) (aw : Nat)
    (signed upper strict : Bool) (x : Tm) (k : Nat) : Std.HashMap Tm (Nat × Nat) :=
  if signed then
    if aw == 0 then m else
    let half := 2 ^ (aw - 1)
    if upper then
      if strict then (if 0 < k && k < half && isNonNegHint tab m x then addBound tab m x 0 (k - 1) else m)
      else (if k < half && isNonNegHint tab m x then addBound tab m x 0 k else m)
    else if strict then (if k + 1 < half then addBound tab m x (k + 1) (half - 1) else m)
    else (if k < half then addBound tab m x k (half - 1) else m)
  else
    let top := mask aw
    if upper then (if strict then (if k > 0 then addBound tab m x 0 (k - 1) else m) else addBound tab m x 0 k)
    else if strict then (if k < top then addBound tab m x (k + 1) top else m)
    else addBound tab m x k top

def learnBounds (tab : Tab) (m : Std.HashMap Tm (Nat × Nat)) (c : Tm) (pos : Bool := true) (fuel : Nat := 16) :
    Std.HashMap Tm (Nat × Nat) :=
  match fuel, c.node? with
  | 0, _ | _, none => m
  | fuel + 1, some i =>
    let n := tab.node! i
    let learnPair (p : Bool) :=
      let m2 := learnBounds tab (learnBounds tab m (argTm 1 n.a) p fuel) (argTm 1 n.b) p fuel
      learnBounds tab m2 (argTm 1 n.a) p fuel
    let cmpOne (signed isStrict : Bool) :=
      let (a, b) := (argTm n.aw n.a, argTm n.aw n.b)
      let st := if pos then isStrict else !isStrict
      match a.cv?, b.cv? with
      | none, some k => addCmpBound tab m n.aw signed pos st a k
      | some k, none => addCmpBound tab m n.aw signed (!pos) st b k
      | _, _ => m
    match n.op with
    | .not => learnBounds tab m (argTm 1 n.a) (!pos) fuel
    | .and => if pos then learnPair true else m
    | .or => if !pos then learnPair false else m
    | .eq =>
      let (a, b, top) := (argTm n.aw n.a, argTm n.aw n.b, mask n.aw)
      let applyEq (x : Tm) (k : Nat) :=
        if pos then addBound tab m x k k
        else if k == 0 && top > 0 then addBound tab m x 1 top
        else if k == top && top > 0 then addBound tab m x 0 (top - 1) else m
      match a.cv?, b.cv? with | none, some k => applyEq a k | some k, none => applyEq b k | _, _ => m
    | .ult => cmpOne false true | .ule => cmpOne false false
    | .slt => cmpOne true true | .sle => cmpOne true false | _ => m

def evalInterval (tab : Tab) (bounds : Std.HashMap Tm (Nat × Nat)) (e : Tm) : Nat × Nat :=
  let rec go : Nat → Tm → Std.HashMap Nat (Nat × Nat) → (Nat × Nat) × Std.HashMap Nat (Nat × Nat)
    | 0, t, memo => (bounds.getD t (0, mask t.w), memo)
    | fuel + 1, t, memo =>
      match t.cv?, t.node? with
      | some v, _ => ((v, v), memo)
      | none, none => ((0, mask t.w), memo)
      | none, some i =>
        if let some r := memo.get? i then (r, memo) else
        let n := tab.node! i; let (m, half) := (mask n.w, if n.w > 0 then 2 ^ (n.w - 1) else 0)
        let goBin (f : Nat → Nat → Nat → Nat → Nat × Nat) :=
          let ((alo, ahi), memo) := go fuel (argTm n.w n.a) memo
          let ((blo, bhi), memo) := go fuel (argTm n.w n.b) memo
          (f alo ahi blo bhi, memo)
        let ((rlo, rhi), memo) := match n.op with
          | .const v => ((v, v), memo) | .var => ((0, min (tab.varHi i) m), memo)
          | .zext => go fuel (argTm n.aw n.a) memo
          | .sext => let ((alo, ahi), memo) := go fuel (argTm n.aw n.a) memo; (if n.aw > 0 && ahi < 2 ^ (n.aw - 1) then (alo, ahi) else (0, m), memo)
          | .extract lo0 => let ((alo, ahi), memo) := go fuel (argTm n.aw n.a) memo; (if lo0 == 0 && ahi ≤ m then (alo, ahi) else (0, m), memo)
          | .add => goBin fun alo ahi blo bhi => if ahi + bhi ≤ m then (alo + blo, ahi + bhi) else (0, m)
          | .sub => goBin fun alo ahi blo bhi => if alo ≥ bhi then (alo - bhi, ahi - blo) else (0, m)
          | .mul => goBin fun alo ahi blo bhi => if ahi * bhi ≤ m then (alo * blo, ahi * bhi) else (0, m)
          | .shl => goBin fun alo ahi blo bhi => if blo == bhi && blo < n.w && ahi <<< blo ≤ m then (alo <<< blo, ahi <<< blo) else (0, m)
          | .lshr => goBin fun alo ahi blo bhi => if blo == bhi && blo < n.w then (alo >>> blo, ahi >>> blo) else (0, ahi)
          | .ashr => goBin fun alo ahi blo bhi => if ahi < half then (if blo == bhi && blo < n.w then (alo >>> blo, ahi >>> blo) else (0, ahi)) else (0, m)
          | .and => goBin fun _ ahi _ bhi => (0, min ahi bhi)
          | .or => goBin fun alo ahi blo bhi => (max alo blo, min m (np2m1 (max ahi bhi)))
          | .udiv => goBin fun alo ahi blo bhi => if blo > 0 then (alo / bhi, ahi / blo) else (0, m)
          | .urem => goBin fun _ ahi blo bhi => if blo > 0 then (0, min ahi (bhi - 1)) else (0, m)
          | .ite => goBin fun alo ahi blo bhi => (min alo blo, max ahi bhi)
          | _ => ((0, m), memo)
        let (blo, bhi) := bounds.getD t (0, m)
        let (fl, fh) := (max rlo blo, min rhi bhi)
        let res := if fl ≤ fh then (fl, fh) else (rlo, rhi)
        (res, memo.insert i res)
  (go 48 e {}).1

def narrowS (ox : S) : EM S := do
  let e ← get; let st := e.st
  if st.pc.isEmpty && st.bounds.isEmpty then return ox
  let b := st.pc.foldl (learnBounds e.tab · ·) st.bounds
  let (lo1, hi1) := evalInterval e.tab b ox.e
  let (nlo, nhi) := (max ox.lo lo1, min ox.hi hi1)
  return if nlo ≤ nhi && (nlo > ox.lo || nhi < ox.hi) then { ox with lo := nlo, hi := nhi } else ox

def assume (c : Tm) (m : Option Model) : EM Unit := do
  let (nc, tab) := (← tm (notT c), (← get).tab)
  modSt fun s => { s with pc := s.pc.push c, known := (s.known.insert c true).insert nc false, model := m, bounds := learnBounds tab s.bounds c }

/-! ## Poison & Checks -/

def pmerge (a b : Poi) : EM Poi := do
  let cap (xs : Poi) : EM Poi :=
    if xs.size > POISON_CAP then do mark "poison-cap-truncated"; pure (xs.extract 0 POISON_CAP) else pure xs
  if a.isEmpty then return ← cap b
  if b.isEmpty then return ← cap a
  let mut out := a
  for (ln, c, m) in b do
    match out.findIdx? (·.1 == ln) with
    | none => out := out.push (ln, c, m)
    | some i =>
      let (_, oc, om) := out[i]!
      match oc, c with
      | .t, _ | _, .t => out := out.set! i (ln, .t, om)
      | .c x, .c y => if x != y then out := out.set! i (ln, .c (← tm (orT [x, y])), om)
  cap out

def pguard (p : Poi) (c : Tm) : EM Poi :=
  p.mapM fun (ln, cond, m) => match cond with
    | .t => pure (ln, .c c, m) | .c x => do pure (ln, .c (← tm (andT [c, x])), m)

def candsOf (key : String × Nat) : EM (Array Cand) := do
  return (((← get).cands.find? (·.1 == key)).map (·.2)).getD #[]

def check (kind : String) (line : Nat) (cond : PC) (condDd : Bool) (msg : String)
    (region : Option String := none) (useLine : Nat := 0) : EM Unit := do
  let key := (kind, line)
  if (← candsOf key).size ≥ (← read).maxCands then stat "checks-skipped"; return
  stat "checks"
  let r ← match cond with | .t => pure Res.sat | .c e => Prod.fst <$> satModel e
  if r == .unsat then return
  if r == .unknown then mark s!"solver-unknown ({kind})"; return
  let st ← getSt
  let parts := st.pc ++ (match cond with | .c e => #[e] | .t => #[])
  let f ← if parts.isEmpty then pure Tm.tt else tm (andT parts.toList)
  let cd : Cand := { kind, line, msg, formula := f, dd := st.pcDd || condDd, region, useLine }
  modify fun e => { e with cands := match e.cands.findIdx? (·.1 == key) with
    | some i => e.cands.modify i fun (k, l) => (k, l.push cd) | none => e.cands.push (key, #[cd]) }

def exprDd (cond : PC) : EM Bool := match cond with
  | .t => pure false
  | .c e => do
    let eng ← get
    let own := (eng.tgVars ++ eng.lidVars).map (·.2) ++ eng.loopVars ++ ((eng.sym.map (·.inputs eng.tab)).getD #[])
    pure ((eng.tab.freeVars e).any (!own.contains ·))

def poisonUse (p : Poi) (useLine : Nat) (use : String) : EM Unit := do
  let st ← getSt
  let live := p.filter fun (_, c, _) => match c with | .t => true | .c e => st.known.get? e != some false
  if live.isEmpty then return
  if live.size > 1 && live.all (·.2.1 != .t) && (← candsOf ("int-overflow", live[0]!.1)).size < (← read).maxCands then
    let cs := live.filterMap fun (_, c, _) => match c with | .c e => some e | .t => none
    if (← satModel (← tm (orT cs.toList))).1 == .unsat then
      modSt fun s => { s with known := cs.foldl (fun k e => k.insert e false) s.known }; return
  for (ln, c, m) in live do
    check "int-overflow" ln c (← exprDd c) s!"{m} (line {ln}); the value is used as {use} (line {useLine})" none useLine

def regionName (uid : Nat) : EM String := do
  if let some m := (← getSt).mem.get? uid then return m.name
  let c ← read
  return if uid < c.nAllocs then ((c.allocs.get? uid).map (·.name)).getD s!"#{uid}" else s!"#{uid}"

def sizeOf (uid : Nat) : EM (Sum Nat Tm) := do
  if let some m := (← getSt).mem.get? uid then return .inl m.size
  if let some z := (← get).symSize.get? uid then return .inr z
  match (← read).allocs.get? uid with
  | some a => pure (.inl a.size) | none => abort s!"access through an invalid address (allocation {uid})"

def access (pv : SV) (pp : Poi) (n : SV) (write : Bool) (line : Nat) : EM Unit := do
  if !pp.isEmpty then poisonUse pp line "memory address"
  let .p uid off := pv | abort s!"access through unknown pointer at line {line}"
  let kind := if write then "oob-write" else "oob-read"
  if uid == 0 then check kind line .t false "access through null pointer" (some "null pointer"); return
  let nStr := match n with | .i k => toString k | _ => "?"
  let rw := if write then "write" else "read"
  if let some m := (← getSt).mem.get? uid then
    if !m.live then check "dead-object" line .t false s!"{rw} of {nStr} bytes of dead {m.name}" (some m.name); return
  let (name, size) := (← regionName uid, ← sizeOf uid)
  let msg := s!"{rw} of {nStr} bytes outside {name}"
  match size, n with
  | .inl size, .i k =>
    if size < k then check kind line .t false msg name; return
    let lim := size - k
    match off with
    | .s x =>
      if x.hi ≤ lim then return
      let x ← narrowS x
      if x.hi ≤ lim then return
      check kind line (.c (← tm (ugtT x.e (Tm.c lim 64)))) x.dd msg name
    | _ => let o := sextInt off.iv 64; if !(0 ≤ o && o ≤ lim) then check kind line .t false msg name
  | _, _ =>
    let zs := match size with | .inl s => Tm.c s 64 | .inr t => t
    let c ← tm do orT [← ultT zs (z n 64), ← ugtT (z off 64) (← bin .sub zs (z n 64))]
    check kind line (.c c) (ddOf #[off, n]) msg name

/-! ## Memory values -/

def ctxL : EM Layout := do return (← read).inp.L

def readBytes (a : AInfo) (so n : Nat) (t : Ty) : EM (Option SV) := do
  let c ← read
  if so + n > a.data.size || so + n > a.state.size then return none
  for k in [so:so + n] do if a.state[k]! != 1 then return none
  match c.codec.dec t (a.data.extract so (so + n)) with
  | .ok v => some <$> fromValM c.inp.L c.nAllocs v | .error _ => pure none

def leU (data : ByteArray) (o n : Nat) : Nat := Id.run do
  let mut v := 0
  for k in [0:n] do v := v + data[o + k]!.toNat * 2 ^ (8 * k)
  return v

def dataRange (uid : Nat) (a : AInfo) (bits n : Nat) : EM (Option (Nat × Nat)) := do
  if !(n == 1 || n == 2 || n == 4 || n == 8) || bits != 8 * n then return none
  if let some r := (← get).ranges.get? (uid, bits) then return r
  let (cnt, lo) := (a.size / n, a.base)
  let r : Option (Nat × Nat) :=
    if cnt > 0 && lo + cnt * n ≤ a.state.size && lo + cnt * n ≤ a.data.size &&
        (List.range (cnt * n)).all (fun k => a.state[lo + k]! == 1) then Id.run do
      let mut mn := leU a.data lo n; let mut mx := mn
      for i in [1:cnt] do let v := leU a.data (lo + i * n) n; mn := min mn v; mx := max mx v
      return some (mn, mx)
    else none
  modify fun e => { e with ranges := e.ranges.insert (uid, bits) r }
  return r

private def overlapPoi (m : AMem) (o : Int) (n : Nat) : EM (Poi × Bool) := do
  let mut poi : Poi := #[]; let mut hit := false
  for (o', cl) in m.cells.toList do
    if o' < o + n && o' + cl.n > o then hit := true; if !cl.p.isEmpty then poi ← pmerge poi cl.p
  return (poi, hit)

def amemGet (m : AMem) (o : Int) (lt : Ty) : EM (SV × Poi) := do
  let c ← read; let (L, n) := (c.inp.L, tySize c.inp.L lt)
  if let some cl := m.cells.get? o then
    if cl.n == n then
      if cl.lt == lt || leafKind cl.lt == leafKind lt then return (cl.v, cl.p)
      if let some x := toValT L cl.lt cl.v then
        if let .ok (d, _) := L.encode cl.lt x n then
          if let .ok v := c.codec.dec lt d then return (← fromValM L c.nAllocs v, cl.p)
      return (← fresh lt, cl.p)
    let (poi, hit) ← overlapPoi m o n
    if hit then mark "poison-overlap-imprecise"
    return (← fresh lt, poi)
  let (poi, hit) ← overlapPoi m o n
  if hit then mark "poison-overlap-imprecise"; return (← fresh lt, poi)
  for (a, b, byte) in m.fills do
    if a ≤ o && o + n ≤ b then
      if let .ok v := c.codec.dec lt ⟨Array.replicate n (UInt8.ofNat byte)⟩ then return (← fromValM L c.nAllocs v, #[])
  return (← fresh lt, #[])

def ceilTo (lo al : Nat) : Nat := (lo + al - 1) / al * al

private def mayBeUnaligned (ox : S) (al : Nat) : EM Bool := do
  if al ≤ 1 then return false
  if ox.lo == ox.hi then return ox.lo % al != 0
  let rem ← tm (if (al &&& (al - 1)) == 0 then bin .and ox.e (Tm.c (al - 1) 64) else bin .urem ox.e (Tm.c al 64))
  return (← satModel (← tm (neT rem (Tm.c 0 64)))).1 != .unsat

def amemLoad (m : AMem) (off : SV) (t : Ty) (align : Option Nat) : EM (SV × Poi) := do
  let L ← ctxL; let leaves := flat L t
  match off with
  | .s ox =>
    let ox ← narrowS ox
    if leaves.size == 1 then
      let lt := leaves[0]!.2; let (n, reqAl) := (tySize L lt, max (align.getD 1) 1)
      let hi : Int := min (ox.hi : Int) ((m.size : Int) - n)
      let (al, lo) ← if ← mayBeUnaligned ox reqAl then
          if (ox.lo : Int) ≤ hi && hi.toNat - ox.lo < 64 then pure (1, ox.lo)
          else do mark "symbolic-unaligned-offset"; return (← fresh t, #[])
        else pure (reqAl, ceilTo ox.lo reqAl)
      if (lo : Int) ≤ hi && (hi.toNat - lo) / al < 64 then
        let mut cands := #[]; let mut o := lo
        while (o : Int) ≤ hi do cands := cands.push (o, ← amemGet m o lt); o := o + al
        let mut poi : Poi := #[]
        for (o', (_, p)) in cands do
          if !p.isEmpty then poi ← pmerge poi (← pguard p (← tm (eqT ox.e (Tm.c o' 64))))
        match L.resolve lt with
        | .int w =>
          let mut e := z (← fresh lt) w
          for (o', (v, _)) in cands do e ← tm do iteT (← eqT ox.e (Tm.c o' 64)) (z v w) e
          return (.s ⟨e, w, 0, mask w, true⟩, poi)
        | .float _ => match cands[0]? with
          | some (_, (SV.f k b, _)) =>
            if cands.all (fun (_, (v, _)) => match v with | .f k' b' => k' == k && b' == b | _ => false) then return (.f k b, poi)
            return (.fs true, poi)
          | _ => return (.fs true, poi)
        | _ => return (← fresh t, #[])
    return (← fresh t, #[])
  | _ =>
    let o0 := sextInt off.iv 64; let mut vals := #[]; let mut poi : Poi := #[]
    for (lo, lt) in leaves do
      let (v, p) ← amemGet m (o0 + lo) lt; vals := vals.push v
      if !p.isEmpty then poi ← pmerge poi p
    return (unflat L t vals, poi)

def loadValue (pv : SV) (t : Ty) (align : Option Nat) : EM (SV × Poi) := do
  let c ← read; let L := c.inp.L
  let .p uid off := pv | return (← fresh t, #[])
  if let some m := (← getSt).mem.get? uid then return ← amemLoad m off t align
  if uid == 0 || uid ≥ c.nAllocs then return (← fresh t, #[])
  let some a := c.allocs.get? uid | return (← fresh t, #[])
  if let (some sp, some idx) := ((← get).sym, c.bytesIdx.get? uid) then
    if let some r ← fieldLoad sp idx off t then return (r, #[])
  if !(c.concOk.getD uid false) then return (← fresh t, #[])
  let n := tySize L t
  match off with
  | .s ox =>
    let ox ← narrowS ox
    if let .int bits := L.resolve t then
      if bits > 1 then
        let (al, hi) := (max (align.getD 1) 1, min (ox.hi : Int) ((a.size : Int) - n))
        let lo := ceilTo ox.lo al
        if (lo : Int) ≤ hi && (hi.toNat - lo) / al < 64 then
          let mut vals := #[]; let mut o := lo
          while (o : Int) ≤ hi do
            match ← readBytes a (o + a.base) n t with | some (.i x) => vals := vals.push (o, x) | _ => return (← fresh t, #[])
            o := o + al
          let mut e := z (← fresh t) bits
          for (o', x) in vals do e ← tm do iteT (← eqT ox.e (Tm.c o' 64)) (Tm.c x bits) e
          stat "ite-loads"; return (.s ⟨e, bits, 0, mask bits, true⟩, #[])
        if al ≥ n then
          if let some (rlo, rhi) ← dataRange uid a bits n then
            let v ← freshInt bits "d" true; stat "range-loads"
            return (match v with | .s x => .s { x with lo := rlo, hi := rhi } | v => v, #[])
    return (← fresh t, #[])
  | _ =>
    let o := sextInt off.iv 64
    if 0 ≤ o && o + n ≤ a.size then if let some v ← readBytes a (o.toNat + a.base) n t then return (v, #[])
    return (← fresh t, #[])

def amemStore (m : AMem) (off : SV) (t : Ty) (v : SV) (p : Poi) (align : Option Nat) : EM AMem := do
  let L ← ctxL; let (leaves, vals) := (flat L t, flatVals L t v)
  match off with
  | .s ox =>
    let ox0 := ox; let ox ← narrowS ox
    let (tot, al) := (tySize L t, max (align.getD 1) 1)
    let (hi, lo) := (min (ox.hi : Int) ((m.size : Int) - tot), ceilTo ox.lo al)
    if leaves.size == 1 && (lo : Int) ≤ hi && (hi.toNat - lo) / al < 64 then
      let (hi0, lo0) := (min (ox0.hi : Int) ((m.size : Int) - tot), ceilTo ox0.lo al)
      if !((lo0 : Int) ≤ hi0 && (hi0.toNat - lo0) / al < 64) then stat "narrowed-alloca"
      let (lt, x) := (leaves[0]!.2, vals.getD 0 .none); let n := tySize L lt
      let mut m := { m with fills := m.fills.filter fun (a, b, _) => b ≤ lo || a ≥ hi + n }
      let mut o := lo
      while (o : Int) ≤ hi do
        let cond ← tm (eqT ox.e (Tm.c o 64))
        let havocCell (m : AMem) (oldP : Poi) : EM AMem := do
          let m := m.cut o (o + n)
          return { m with cells := m.cells.insert o { n, lt, v := ← fresh lt, p := ← pmerge p oldP, stamp := ← newStamp } }
        match m.cells.get? o, L.resolve lt with
        | some cl, .int w =>
          if cl.n == n && (cl.lt matches .int _) then
            let nv ← tm (ite (.s ⟨cond, 1, 0, 1, ox.dd⟩) x cl.v w)
            let np ← pmerge (← pguard p cond) (← pguard cl.p (← tm (notT cond)))
            m := { m with cells := m.cells.insert o { n, lt, v := nv, p := np, stamp := ← newStamp } }
          else m ← havocCell m cl.p
        | some cl, _ =>
          let same := cl.n == n && (match cl.v, x with | .f k b, .f k' b' => k == k' && b == b' | _, _ => false)
          if !same then m ← havocCell m cl.p
          else if !p.isEmpty then
            let np ← pmerge (← pguard p cond) (← pguard cl.p (← tm (notT cond)))
            m := { m with cells := m.cells.insert o { cl with p := np, stamp := ← newStamp } }
        | none, _ => m ← havocCell m #[]
        o := o + al
      for (o', cl) in m.cells.toList do
        if o' < hi + n && o' + cl.n > lo && (o' - lo) % (al : Int) != 0 then m := { m with cells := m.cells.erase o' }
      return m
    stat "alloca-havoc"; return { m with cells := {}, fills := #[] }
  | _ =>
    let o0 := sextInt off.iv 64; let mut m := m
    for ((lo, lt), x) in leaves.zip vals do
      let n := tySize L lt; m := m.cut (o0 + lo) (o0 + lo + n)
      m := { m with cells := m.cells.insert (o0 + lo) { n, lt, v := x, p, stamp := ← newStamp } }
    return m

def storeValue (pv : SV) (t : Ty) (v : SV) (p : Poi) (align : Option Nat) : EM Unit := do
  let .p uid off := pv | return
  let some m := (← getSt).mem.get? uid | return
  if !m.live then return
  let m ← amemStore m off t v p align
  modSt fun s => { s with mem := s.mem.insert uid m }

/-! ## Pointers, GEP, casts -/

def ptrFromInt (p : SV) : EM SV := do
  let c ← read
  match p with
  | .s x =>
    if (x.lo >>> 40) != (x.hi >>> 40) || x.lo == 0 then return .pu "integer converted to pointer"
    let uid := x.lo >>> 40
    if c.nAllocs ≤ uid && uid < ALLOCA_UID0 then return .pu s!"invalid address 0x{hex x.lo}"
    return .p uid (← tm (binop .sub p (.i (uid * 2 ^ 40 + PTR_CENTER)) 64))
  | .i v => pure (ptrOfInt c.nAllocs v) | _ => pure (.pu "integer converted to pointer")

def ptrToInt (p : SV) : EM SV := do
  let .p uid off := p | abort "ptrtoint of unknown pointer"
  if uid == 0 then pure off else tm (binop .add off (.i (uid * 2 ^ 40 + PTR_CENTER)) 64)

def gepValue (base : SV) (srcTy : Ty) (idx : Array (Ty × SV × Poi)) : EM (SV × Poi) := do
  let L ← ctxL
  let .p uid off0 := base | match base with | .pu _ => return (base, #[]) | _ => abort "vector GEP"
  let poi ← idx.foldlM (fun p (_, _, ip) => if ip.isEmpty then pure p else pmerge p ip) #[]
  let constIdx (pos : Nat) : Option Int := match idx[pos]? with | some (_, .i v, _) => some (v : Int) | _ => none
  let steps ← match AIRLean.IR.EvalDomain.planGep L srcTy idx.size constIdx with | .ok (s, _) => pure s | .error msg => abort msg
  let dom : AIRLean.IR.EvalDomain.GepDomain (Ty × SV) SV EM :=
    { zero := pure (.i 0), addConst := fun off c => tm (binop .add off (.i c) 64),
      addScaled := fun off (ity, iv) sz => match L.resolve ity with
        | .int bits => tm do binop .add off (← binop .mul (← resize iv bits 64 true) (.i (sz % 2 ^ 64)) 64) 64
        | _ => abort "vector GEP index" }
  let off ← AIRLean.IR.EvalDomain.evalGepFromM dom (fun pos => let (ity, iv, _) := idx.getD pos (.void, .none, #[]); pure (ity, iv)) off0 steps
  return (.p uid off, poi)

def fz (k : FKind) (b : UInt64) : EM UInt64 := do return AIRLean.Sem.Float.fz32 k (← read).inp.ftz b

def viaOps (r : R Val) : EM SV := do
  let c ← read
  match r with | .ok v@(.flt ..) | .ok v@(.int ..) => fromValM c.inp.L c.nAllocs v | _ => pure (.fs true)

def reinterpret (x : SV) (st dt : Ty) : EM SV := do
  let c ← read; let L := c.inp.L
  if let some v := toValT L st x then
    if let .ok (d, _) := L.encode st v (max (tySize L st) (tySize L dt)) then
      if let .ok r := c.codec.dec dt (d.extract 0 (tySize L dt)) then return ← fromValM L c.nAllocs r
  let (sl, dl) := (flat L st, flat L dt)
  let intLeaf : Ty → Bool | .int b => b > 1 | _ => false
  if sl.all (intLeaf ·.2) && dl.all (intLeaf ·.2) then
    let xs := flatVals L st x
    let parts := (sl.zip xs).map fun ((_, lt), v) => z v (match lt with | .int b => b | _ => 0)
    let whole ← if parts.size == 1 then pure parts[0]! else tm (parts.reverse.extract 1 parts.size |>.foldlM concatT parts.back!)
    let dd := ddOf xs; let mut outs := #[]; let mut pos := 0
    for (_, lt) in dl do
      let bits := match lt with | .int b => b | _ => 0
      outs := outs.push (mkS (← tm (extractT (pos + bits - 1) pos whole)) bits 0 (mask bits) dd); pos := pos + bits
    return unflat L dt outs
  fresh dt true

private def castAux (fuel : Nat) (op : CastOp) (x : SV) (st dt : Ty) (line : Nat) : EM (SV × Poi) := do
  let fuel + 1 := fuel | abort "cast nesting depth exceeded"
  let c ← read; let L := c.inp.L; let (st, dt) := (L.resolve st, L.resolve dt)
  if let (.vec _ se, .t es) := (st, x) then
    if op != .bitcast then
      let de := match dt with | .vec _ e => e | t => t
      let mut out := #[]; let mut p : Poi := #[]
      for e in es do
        let (r, q) ← castAux fuel op e se de line; out := out.push r
        if !q.isEmpty then p ← pmerge p q
      return (.t out, p)
  let bits : Ty → Nat | .int b => b | _ => 64
  match op with
  | .zext => return (← tm (resize x (bits st) (bits dt)), #[])
  | .sext => return (← tm (resize x (bits st) (bits dt) true), #[])
  | .trunc => return (← tm (truncV x (bits st) (bits dt)), #[])
  | .addrspacecast => return (x, #[])
  | .ptrtoint => return (← tm (resize (← ptrToInt x) 64 (bits dt)), #[])
  | .inttoptr => return (← ptrFromInt (← tm (resize x (bits st) 64)), #[])
  | .bitcast =>
    if ((st matches .ptr ..) && (dt matches .ptr ..)) || st == dt then return (x, #[])
    return (← reinterpret x st dt, #[])
  | .fpext | .fptrunc => match x with
    | .f k b => return (← viaOps (c.inp.ops.fcast op [] st dt (.flt k b)), #[]) | _ => return (x, #[])
  | .sitofp | .uitofp => match x with
    | .s sx => return (.fs sx.dd, #[])
    | .i v => return (← viaOps (c.inp.ops.fcast op [] st dt (.int (bits st) (UInt64.ofNat v))), #[])
    | _ => return (.fs true, #[])
  | .fptosi | .fptoui =>
    let (w, nm) := (bits dt, if op == .fptosi then "fptosi" else "fptoui")
    match x, st with
    | .f _ b, .float k =>
      let (lo, hi) : Int × Int := if op == .fptosi then (-(2 ^ (w - 1) : Int), 2 ^ (w - 1) - 1) else (0, 2 ^ w - 1)
      match AIRLean.Sem.Float.truncI k (← fz k b) with
      | some v => return (.i (toU v w), if v < lo || v > hi then #[(line, .t, s!"{nm} out of range")] else #[])
      | none => return (.i 0, #[(line, .t, s!"{nm} out of range")])
    | .fs dd, _ => return (← freshInt w "f" dd, #[])
    | _, _ => return (← freshInt w "f" true, #[])

def cast (op : CastOp) (x : SV) (st dt : Ty) (line : Nat) : EM (SV × Poi) := castAux 1024 op x st dt line

/-! ## Threads & Initial State -/

def threadVar (name : String) (hi : Nat) : EM (Tm × Tm) := do
  let w := max 1 (if hi == 0 then 0 else Nat.log2 hi + 1)
  let v ← tm (var name w (some hi))
  return (v, ← tm (zextT (32 - w) v))

def setupThreads : EM Unit := do
  let case := (← read).inp.case
  let d3 (k : String) : Array Nat := let a := (case.getObjValAs? (Array Nat) k).toOption.getD #[]; #[a.getD 0 1, a.getD 1 1, a.getD 2 1]
  let (T, G, threads) := (d3 "threadgroup_size", d3 "grid", (case.getObjValAs? String "dispatch").toOption == some "threads")
  let b (op : IR.BinOp) (x y : SV) (w : Nat := 32) : EM SV := tm (binop op x y w)
  let sym := (← get).sym
  let launchAxis (isGrid : Bool) (arr : Array Nat) : EM (Array SV) :=
    #[0, 1, 2].mapM fun k => match sym with | some sp => tm (sp.launch isGrid k arr[k]!) | none => pure (SV.i arr[k]!)
  let (Tv, Gv) := (← launchAxis false T, ← launchAxis true G)
  let mut tg := #[]; let mut lid := #[]; let mut tsz := #[]; let mut tpg := #[]; let mut gsz := #[]
  for k in [0:3] do
    let (Tk, Gk) := (Tv[k]!, Gv[k]!)
    let (tpgk, gk) ← if threads then do
        let (G64, T64) := (← tm (resize Gk 32 64), ← tm (resize Tk 32 64))
        pure (← tm (truncV (← b .udiv (← b .add G64 (← b .sub T64 (.i 1) 64) 64) T64 64) 64 32), Gk)
      else pure (Gk, ← b .mul Gk Tk)
    let mut tgk : SV := .i 0
    if tpgk.isS || tpgk.iv > 1 then
      let hi := (match tpgk with | .s x => x.hi | v => v.iv) - 1
      let (v, e) ← threadVar s!"tg{k}" hi; tgk := .s ⟨e, 32, 0, hi, false⟩
      let bc ← tm (ultT e (z tpgk 32))
      modify fun en => { en with tgVars := en.tgVars.push (k, v.node?.get!), base := en.base.push bc }
    let tszk ← if threads then
        if !Tk.isS && !Gk.isS && Tk.iv != 0 && Gk.iv % Tk.iv == 0 then pure Tk
        else do tm (umin Tk (← b .sub Gk (← b .mul tgk Tk)) 32)
      else pure Tk
    let mut lidk : SV := .i 0
    if Tk.isS || Tk.iv > 1 then
      let hi := (match Tk with | .s x => x.hi | v => v.iv) - 1
      let (v, e) ← threadVar s!"lid{k}" hi; lidk := .s ⟨e, 32, 0, hi, false⟩
      let bc ← tm (ultT e (z tszk 32))
      modify fun en => { en with lidVars := en.lidVars.push (k, v.node?.get!), base := en.base.push bc }
    tg := tg.push tgk; lid := lid.push lidk; tsz := tsz.push tszk; tpg := tpg.push tpgk; gsz := gsz.push gk
  let tidx ← b .add lid[0]! (← b .mul tsz[0]! (← b .add lid[1]! (← b .mul tsz[1]! lid[2]!)))
  let mul3_64 (xs : Array SV) : EM SV := do
    b .mul (← b .mul (← tm (resize xs[0]! 32 64)) (← tm (resize xs[1]! 32 64)) 64) (← tm (resize xs[2]! 32 64)) 64
  let ceilDiv32 (x : SV) (d : Nat) : EM SV := do tm (truncV (← b .udiv (← b .add x (.i (d - 1)) 64) (.i d) 64) 64 32)
  let (nthr64, dthr64, lane) := (← mul3_64 tsz, ← mul3_64 Tv, ← b .urem tidx (.i SIMD))
  let pos ← #[0, 1, 2].mapM fun k => do b .add (← b .mul tg[k]! Tv[k]!) lid[k]!
  let bi3 := Std.HashMap.ofList [
    ("thread_position_in_grid", pos), ("thread_position_in_threadgroup", lid),
    ("threadgroup_position_in_grid", tg), ("threads_per_threadgroup", tsz),
    ("dispatch_threads_per_threadgroup", Tv), ("threadgroups_per_grid", tpg),
    ("threads_per_grid", gsz), ("grid_origin", #[.i 0, .i 0, .i 0]), ("grid_size", gsz)]
  let bi1 := Std.HashMap.ofList [
    ("thread_index_in_threadgroup", tidx), ("thread_index_in_simdgroup", lane),
    ("simdgroup_index_in_threadgroup", ← b .udiv tidx (.i SIMD)),
    ("simdgroups_per_threadgroup", ← ceilDiv32 nthr64 SIMD),
    ("dispatch_simdgroups_per_threadgroup", ← ceilDiv32 dthr64 SIMD),
    ("threads_per_simdgroup", .i SIMD), ("thread_execution_width", .i SIMD),
    ("thread_index_in_quadgroup", ← b .urem tidx (.i 4)),
    ("quadgroup_index_in_threadgroup", ← b .udiv tidx (.i 4)),
    ("quadgroups_per_threadgroup", ← ceilDiv32 nthr64 4),
    ("dispatch_quadgroups_per_threadgroup", ← ceilDiv32 dthr64 4)]
  modify fun en => { en with bi3, bi1, lane }
  if let some sp := sym then let cs ← tm sp.constraints; modify fun en => { en with base := en.base ++ cs }
  for bc in (← get).base do modify fun en => { en with solver := en.solver.push bc }

def builtin (name : String) (ty : Ty) : EM SV := do
  let nm := if name.startsWith "air." then (name.drop 4).toString else name
  let e ← get
  let v3 ← match e.bi3.get? nm with
    | some v => pure v
    | none => match e.bi1.get? nm with | some s => pure #[s, .i 0, .i 0] | none => abort s!"unsupported builtin {name}"
  match (← ctxL).resolve ty with
  | .int w => tm (resize v3[0]! 32 w)
  | .vec n (.int w) => .t <$> (List.range n).toArray.mapM fun k => tm (resize (v3.getD k (.i 0)) 32 w)
  | t => abort s!"builtin {name} of type {repr t}"

def witness (m : Model) : EM (Array Nat × Array Nat) := do
  let e ← get
  return (e.tgVars.foldl (fun a (k, v) => a.set! k (m.getD v 0)) #[0, 0, 0],
          e.lidVars.foldl (fun a (k, v) => a.set! k (m.getD v 0)) #[0, 0, 0])

def initialState : EM St := do
  let c ← read
  let some kfi := c.fnIdx.get? c.inp.kernel | abort s!"call to undefined function {c.inp.kernel}"
  let fi := c.fis[kfi]!
  let mut regs : Std.HashMap String (SV × Poi) := {}
  for (p, i) in fi.fn.params.zipIdx do
    let v ← match c.inp.args[i]? with
      | some (.inl v) => fromValM c.inp.L c.nAllocs v | some (.inr (nm, ty)) => builtin nm ty | none => fresh p.ty
    regs := regs.insert p.name (v, #[])
  return { frames := #[{ fi := kfi, blk := 0, ip := fi.nphi.getD 0 0, regs, retDst := none }] }

end AIRLean.Symb.Search
