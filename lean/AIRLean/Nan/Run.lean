import AIRLean.Sem.Concrete
import AIRLean.Sem.GroupEval
import AIRLean.Sem.Tensor

/-!
# A launch run with an observer on every step

Runs a launch's threadgroups with `Sem.GroupEval` threads one instruction at a time, handing each
step to an `Obs` (`Nan/BirthRun.lean`, `Nan/ShadowRun.lean`) in `Machine.run_tg` schedule order.
-/

namespace AIRLean.Nan.Run
open AIRLean.IR AIRLean.Sem AIRLean.Sem.Eval AIRLean.Sem.Group

abbrev Th := GroupEval.Th Concrete.Priv

structure Cfg where
  ops : Ops Concrete.Priv
  prog : Prog
  cd : GroupEval.Codec
  cap : Nat
  approxAt : Nat → Nat → Array Val → Option Bool := fun _ _ _ => none

def swapOnly (ins : PI) : Bool :=
  match ins.op with
  | .ext name rty as =>
    let nm := match name.splitOn "." with
      | "air" :: fam :: _ => Float.stripPrec fam
      | "llvm" :: b :: _ => b
      | _ => ""
    (nm == "fmin" || nm == "fmax" || nm == "minnum" || nm == "maxnum") && as.size == 2 &&
      (as[0]! matches .const _) && (as[1]! matches .reg _) && !Concrete.callApprox name rty
  | _ => false

structure Step where
  ctx : ThreadCtx
  ins : PI
  vals : Array Val
  rdst : Nat
  depth : Nat
  depth' : Nat
  pc' : Nat
  ev : Bool
  res : Val
  approx : Bool
  undef : Bool
  deriving Inhabited

structure Obs (τ γ : Type) where
  init : τ
  step : γ → τ → Step → γ × τ
  collResult : γ → τ → Step → Val → γ × τ := fun g th _ _ => (g, th)
  memTainted : γ → Val → Nat → Bool := fun _ _ _ => false
  memMark : γ → Val → Nat → Bool → γ := fun g _ _ _ => g
  argsTainted : γ → τ → Step → Bool := fun _ _ _ => false
  tensorResult : γ → τ → Step → String → Array Val → Array (Val × _root_.Float) →
    Option FKind → Bool → γ × τ := fun g th _ _ _ _ _ _ => (g, th)
  full : γ → Bool := fun _ => false
  tgStart : γ → γ := id

def opnds : POp → Array Opnd
  | .ibin _ _ _ a b | .fbin _ _ _ a b | .icmp _ _ a b | .fcmp _ _ _ a b => #[a, b]
  | .fneg _ _ a | .freeze a | .cast _ _ _ _ a _ | .extractvalue a _ => #[a]
  | .select c t f _ => #[c, t, f]
  | .gep _ _ b idx _ => #[b] ++ idx
  | .load _ p _ => #[p]
  | .store _ v p _ => #[v, p]
  | .alloca _ c _ => c.toArray
  | .call _ args | .ext _ _ args | .sync _ _ args _ => args
  | .condbr c _ _ | .switch c _ _ => #[c]
  | .ret v => v.toArray
  | .extractelement v i _ => #[v, i]
  | .insertelement v e i _ => #[v, e, i]
  | .shufflevector a b _ _ => #[a, b]
  | .insertvalue a e _ => #[a, e]
  | .atomicrmw _ _ _ p v => #[p, v]
  | .cmpxchg _ _ _ _ p c n => #[p, c, n]
  | .br _ | .fence _ | .fault _ => #[]

private def extName? : POp → Option String
  | .ext n _ _ => some n
  | _ => none

private def curIns (c : Cfg) (t : Thread) : PI :=
  (c.prog.fns.getD t.fn default).code.getD t.pc default

structure OT (τ : Type) where
  g : Th
  o : τ
  lazy : Bool := true
  pending : Option Step := none
  gotColl : Option Val := none
  tens : Bool := false

instance {τ : Type} [Inhabited τ] : Inhabited (OT τ) := ⟨{ g := default, o := default }⟩

abbrev St (τ : Type) := Group.St (OT τ) Mem

section
variable {τ γ : Type} [Inhabited τ] (c : Cfg) (o : Obs τ γ)

def lift (ot : OT τ) (stp? : Option Step := none) : Yield Th Mem → Yield (OT τ) Mem
  | .load l n line s k => .load l n line { ot with g := s } fun ot bs => { ot with g := k ot.g bs, lazy := true }
  | .store l b line s => .store l b line { ot with g := s }
  | .atomic l n u od sc line s k =>
    .atomic l n u od sc line { ot with g := s } fun ot bs => { ot with g := k ot.g bs, lazy := true }
  | .fence fl od sc s => .fence fl od sc { ot with g := s }
  | .coll site prio co args s k =>
    .coll site prio co args { ot with g := s, pending := stp? } fun ot out =>
      { ot with g := k ot.g out, gotColl := some out.val, lazy := true }
  | .barrier site prio fl s => .barrier site prio fl { ot with g := s, lazy := true }
  | .spin l v line s => .spin l v line { ot with g := s, lazy := true }
  | .done s => .done { ot with g := s }
  | .fault f line s => .fault f line { ot with g := s }

def lazyNext (ot : OT τ) : Yield (OT τ) Mem :=
  if ot.lazy then .fence 0 .monotonic 0 { ot with lazy := false }
  else .fault (.unsupported "a thread ran outside its turn") 0 ot

def fullMark : String := "observer: enough seen"

private def orunGo (fuel : Nat) (ot : OT τ) (g : γ) : Yield (OT τ) Mem × γ :=
  match fuel with
  | 0 => (.fault .budget 0 ot, g)
  | fuel + 1 =>
    let lim := ot.g.stepCap.elim c.cap (min · c.cap)
    if ot.g.t.steps ≥ lim then (.fault .budget 0 ot, g) else
    let t := ot.g.t; let notes0 := t.notes; let t := { t with notes := 0 }
    let pm := ot.g.pm
    let ot := { ot with g := { ot.g with t := default, pm := default } }
    let ins := curIns c t
    let vals := (opnds ins.op).map (fetch t.regs)
    let (ctx, rdst, depth, fn0) := (t.ctx, t.dst, t.depth, t.fn)
    if let some name := (extName? ins.op).filter fun n => Tensor.isTensor n && !PackedFloat.isPackedNumeric n then
      let stp : Step := { ctx, ins, vals, rdst, depth, depth' := depth, pc' := t.pc + 1,
                          ev := true, res := unset, approx := false, undef := false }
      let t := { t with notes := notes0 ||| t.notes, steps := t.steps + 1 }
      let ot' : OT τ := { ot with g := { ot.g with t, pm }, pending := some stp, tens := true }
      if name.startsWith (Tensor.MM ++ "run") || name.startsWith (Tensor.CONV ++ "run_") then
        (.coll ins.line 0 { kind := .any } #[] ot' (fun x _ => x), g)
      else (.fence 0 .monotonic 0 ot', g)
    else
      let approx := !(ins.op matches .sync ..) &&
        (c.approxAt t.fn t.pc t.regs).getD (ins.note &&& noteApprox != 0 && !swapOnly ins)
      let finishStep (ev : Bool) (t' : Thread) (pm' : Concrete.Priv) : Step × OT τ × γ :=
        let res := if ins.dst != 0 && !ev && t'.depth == depth && t'.fn == fn0 then t'.regs.getD ins.dst unset else unset
        let stp : Step := { ctx, ins, vals, rdst, depth, depth' := t'.depth, pc' := t'.pc, ev, res, approx,
                            undef := t'.notes &&& noteUndef != 0 }
        let (g', oo) := o.step g ot.o stp
        (stp, { ot with g := { ot.g with t := { t' with notes := notes0 ||| t'.notes }, pm := pm' }, o := oo }, g')
      match Eval.step c.ops c.prog GroupEval.noHook t pm () with
      | .next t' pm' _ =>
        let (_, ot, g) := finishStep false t' pm'
        if o.full g then (.fault (.unsupported fullMark) 0 ot, g) else orunGo fuel ot g
      | .stop e t' pm' _ =>
        let (stp, ot, g) := finishStep true t' pm'
        if o.full g then (.fault (.unsupported fullMark) 0 ot, g) else
        match GroupEval.request (M := Mem) c.ops c.cd ot.g e with
        | .inl y => (lift ot (some stp) y, g)
        | .inr th => orunGo fuel { ot with g := th } g

def orun (ot : OT τ) (g : γ) : Yield (OT τ) Mem × γ :=
  let (ot, g, stopNow) := match ot.pending, ot.gotColl with
    | some stp, some res =>
      let (g', oo) := o.collResult g ot.o stp res
      ({ ot with o := oo, pending := none, gotColl := none }, g', o.full g')
    | _, _ => (ot, g, false)
  if stopNow then (.fault (.unsupported fullMark) 0 ot, g) else
  let th := ot.g
  if th.spinning then (lift ot none (GroupEval.next (M := Mem) c.ops c.prog c.cd c.cap th), g) else
  let fuel := 2 * c.cap + 64
  match th.stage with
  | .run => orunGo c o fuel ot g
  | .mload ety n _ [] got =>
    orunGo c o fuel { ot with g := GroupEval.resumed th (some (.vec (got ++ Array.replicate (n - got.size) (.undef ety)))) } g
  | _ => (lift ot none (GroupEval.next (M := Mem) c.ops c.prog c.cd c.cap th), g)

def faultText : Fault → String
  | .oob a off n size w => s!"{if w then "write" else "read"} of {n} bytes at {off} of allocation {a} (size {size})"
  | .nullDeref w => s!"{if w then "write" else "read"} through null"
  | .dead a w => s!"{if w then "write" else "read"} of dead allocation {a}"
  | .constWrite a off n => s!"write of {n} bytes to read-only constant allocation {a} at {off}"
  | .divByZero => "division by zero"
  | .divOverflow => "division overflow"
  | .unreachable => "unreachable"
  | .uninit a off n => s!"uninitialised read of {n} bytes at {off} of allocation {a}"
  | .poisonUse w => s!"poison or undef used as {w}"
  | .unsupported w => w
  | .budget => "the step budget"

structure NanTS (τ γ : Type) where
  ots : Std.HashMap Nat (OT τ)
  mem : Mem
  g : γ
  reads : Array Val := #[]
  readTainted : Bool := false
  dstFk : Option FKind := none

private def resolveAddr (line j : Nat) (p : Val) : Tensor.TM (NanTS τ γ) (NanTS τ γ × OT τ × Nat × Ptr × Bool) := do
  let s ← get
  let some ot := s.ots.get? j | Tensor.fb "a tensor operation's thread"
  let .ptr sp q := p | Tensor.fb s!"a tensor address at line {line}"
  pure (s, ot, sp, q, ot.g.pm.base ≤ q.alloc && q.alloc < ot.g.pm.base + Concrete.privMax)

private def sharedLoc (line sp : Nat) (q : Ptr) : Tensor.TM (NanTS τ γ) Loc := do
  if q.off < 0 then Tensor.fb s!"negative tensor offset at line {line}"
  pure { alloc := q.alloc, off := q.off.toNat, space := if sp == 0 then 1 else sp }

private def liftMem {α : Type} (line : Nat) (priv : Bool) : Except Fault α → Tensor.TM (NanTS τ γ) α
  | .ok v => pure v
  | .error f => Tensor.fb (if priv then s!"a tensor access of thread memory at line {line}: {faultText f}"
                           else s!"{faultText f} at line {line}")

def nanTPort : Tensor.Port (NanTS τ γ) where
  ld j line p _ ty := do
    let (s, ot, sp, q, isPriv) ← resolveAddr line j p
    let v ← if isPriv then liftMem line true (c.ops.load ot.g.pm ty (.ptr 0 q) none)
      else do
        let l ← sharedLoc line sp q
        let bs ← liftMem line false (Concrete.bytes.load s.mem l (c.cd.size ty))
        liftMem line false (c.cd.dec ty bs)
    let reads := if v matches .flt .. || v matches .vec .. then s.reads.push v else s.reads
    set { s with reads, readTainted := s.readTainted || o.memTainted s.g p (c.cd.size ty) }
    pure (v, {})
  st j line p _ ty v _ := do
    let (s, ot, sp, q, isPriv) ← resolveAddr line j p
    let fk? := match v with | .flt fk _ => some fk | _ => none
    let g' := o.memMark s.g p (c.cd.size ty) (s.readTainted || hasUndef v)
    if isPriv then
      let pm ← liftMem line true (c.ops.store ot.g.pm ty v (.ptr 0 q) none)
      set { s with ots := s.ots.insert j { ot with g := { ot.g with pm } }, g := g', dstFk := s.dstFk <|> fk? }
    else
      let l ← sharedLoc line sp q
      let bs ← liftMem line false (c.cd.enc ty v)
      let m ← liftMem line false (Concrete.bytes.store s.mem l bs)
      set { s with mem := m, g := g', dstFk := s.dstFk <|> fk? }
  edge _ _ _ := pure ()

private def runTM {α : Type} (m : Tensor.TM (NanTS τ γ) α) (ts : NanTS τ γ) : Except String (α × NanTS τ γ) :=
  match m.run ts with
  | .ok v ts' => .ok (v, ts')
  | .error (.fallback w) _ | .error (.stop w) _ => .error w

def advanceTensor (ot : OT τ) (v? : Option Val) : OT τ :=
  let t := ot.g.t; let ins := curIns c t
  let regs := match v? with | some v => if ins.dst != 0 then t.regs.set! ins.dst v else t.regs | none => t.regs
  { ot with g := { ot.g with t := { t with pc := t.pc + 1, regs } }, tens := false, pending := none }

def nanTensorStep (st : St τ) (g : γ) (j : Nat) (s : OT τ) : Except String (OT τ × St τ × γ) := do
  let some stp := s.pending | throw "missing pending tensor step"
  let .ext name rty _ := stp.ins.op | throw "non-ext tensor step"
  let ctx := s.g.t.ctx
  let call : Tensor.Call := {
    name, args := stp.vals, shs := stp.vals.map fun _ => {}, rty,
    lane := ctx.tidx % Tensor.SIMD, tidx := ctx.tidx, line := stp.ins.line }
  let ts0 : NanTS τ γ := {
    ots := ({} : Std.HashMap Nat (OT τ)).insert j s, mem := st.mem, g,
    readTainted := o.argsTainted g s.o stp }
  let (v?, ts) ← runTM (Tensor.anyCall (nanTPort c o) j call) ts0
  let ot1 := advanceTensor c (ts.ots.getD j s) (v?.map (·.1))
  let stp' := { stp with ev := false, res := (v?.map (·.1)).getD unset, approx := stp.approx || ts.readTainted }
  let (g', oo) := o.step ts.g ot1.o stp'
  pure ({ ot1 with o := oo }, { st with mem := ts.mem }, g')

def nanTensorRun (st : St τ) (g : γ) : Except String (Option (St τ × γ)) := do
  let mut first? : Option (Nat × Nat × String × Bool) := none
  let mut js : List Nat := []
  for h : j in [0:st.ths.size] do
    if let .coll s0 _ _ _ ot _ := st.ths[j] then
      if ot.tens then
        match first? with
        | none =>
          if let some stp := ot.pending then
            let name := (extName? stp.ins.op).getD ""
            let whole := name.startsWith (Tensor.CONV ++ "run_") ||
              !(Tensor.runScopeArg? name stp.vals matches some (.int _ 32))
            first? := some (j, s0, name, whole); js := [j]
        | some (j0, site, _, whole) =>
          if s0 == site && (whole || j / Tensor.SIMD == j0 / Tensor.SIMD) then js := js ++ [j]
  let some (j0, site, name, _) := first? | return none
  if js.isEmpty then return none
  let mut ots : Std.HashMap Nat (OT τ) := {}
  let mut ls : Array Tensor.Lane := #[]
  let mut leadStep : Step := default
  for j in js do
    if let .coll _ _ _ _ ot _ := st.ths[j]! then
      ots := ots.insert j ot
      if j == j0 then if let some stp := ot.pending then leadStep := stp
      let args := (ot.pending.map (·.vals)).getD #[]
      ls := ls.push { j, lane := ot.g.t.ctx.tidx % Tensor.SIMD, tidx := ot.g.t.ctx.tidx,
                      args, shs := args.map fun _ => {} }
  let initTainted := ls.any fun l =>
    ((ots.get? l.j).bind fun ot => ot.pending.map (o.argsTainted g ot.o ·)).getD false
  let nargs := (ls[0]?.map (·.args.size)).getD 0
  let run : Tensor.TM (NanTS τ γ) (Array (Val × _root_.Float)) ←
    match Tensor.convRun? name nargs, Tensor.runSlots name nargs with
    | some (ta, tw, td, coop), _ => pure (Tensor.runConvWithRef (nanTPort c o) ta tw td coop site ls)
    | none, some (ops, slots, v2) => pure (Tensor.runMatmulWithRef (nanTPort c o) ops slots v2 site ls)
    | none, none => throw s!"tensor run {name}"
  let (pairs, ts) ← runTM run { ots, mem := st.mem, g, readTainted := initTainted }
  let lead := ts.ots.getD j0 default
  let (g', oo) := o.tensorResult ts.g lead.o leadStep name ts.reads pairs ts.dstFk ts.readTainted
  let mut ths := st.ths
  for j in js do
    let ot := ts.ots.getD j default
    let ot := if j == j0 then { ot with o := oo } else ot
    ths := ths.set! j (lazyNext { advanceTensor c ot none with lazy := true })
  return some ({ st with ths, mem := ts.mem, cur := 0 }, g')

def act (st : St τ) (g : γ) (j : Nat) : Except String (St τ × γ) :=
  let run (s : OT τ) (st : St τ) (g : γ) : Except String (St τ × γ) :=
    let (y, g) := orun c o { s with lazy := false } g
    .ok ({ st with ths := st.ths.set! j y }, g)
  let faultAt {α : Type} (line : Nat) (f : Fault) : Except String α :=
    .error (if line == 0 then faultText f else s!"{faultText f} at line {line}")
  let y := st.ths[j]!
  let st := { st with ths := st.ths.set! j default, cur := j }
  let mem := Concrete.bytes
  match y with
  | .fence _ _ _ s =>
    if s.tens then
      match nanTensorStep c o st g j s with
      | .ok (s', st', g') => if o.full g' then .error fullMark else run s' st' g'
      | .error w => .error w
    else run s st g
  | .load l n line s k => match mem.load st.mem l n with
    | .ok bs => run (k s bs) st g
    | .error f => faultAt line f
  | .store l bs line s => match mem.store st.mem l bs with
    | .ok m => run s { st with mem := m } g
    | .error f => faultAt line f
  | .atomic l n upd _ _ line s k => match mem.load st.mem l n with
    | .error f => faultAt line f
    | .ok old => match upd old with
      | none => run (k s old) st g
      | some new =>
        if new.size ≠ n then .error "atomic result of another size" else
        match mem.store st.mem l new with
        | .ok m => run (k s old) { st with mem := m } g
        | .error f => faultAt line f
  | .fault f line _ => faultAt line f
  | _ => .error "bad choice"

private def runTgAux (fuel : Nat) (st : St τ) (g : γ) : St τ × γ × Option String :=
  match fuel with
  | 0 => (st, g, some "the step budget")
  | fuel + 1 =>
    let fireOrStop (label : String) : Except (Group.Stopped (OT τ) Mem) (St τ) → St τ × γ × Option String
      | .ok st => runTgAux fuel st g
      | .error (.fault _ _ _ f, st) => (st, g, some s!"{label}: {faultText f}")
      | .error (_, st) => (st, g, some s!"{label}: bad choice")
    match Group.firstFrom st.ths st.cur with
    | some j => match act c o st g j with
      | .ok (st, g) => runTgAux fuel st g
      | .error w => (st, g, some w)
    | none =>
      if let some st := Group.wake lazyNext Concrete.bytes st then runTgAux fuel st g else
      if st.ths.any (·.isColl) then
        match nanTensorRun c o st g with
        | .ok (some (st', g')) => if o.full g' then (st', g', some fullMark) else runTgAux fuel st' g'
        | .error w => (st, g, some s!"tensor: {w}")
        | .ok none => fireOrStop "collective" (Group.fireRound lazyNext st)
      else if st.ths.any (·.isSpin) then (st, g, some "a spin-wait on another threadgroup")
      else if st.ths.all (·.isDone) then (st, g, none)
      else fireOrStop "barrier" (Group.fireBarrier lazyNext st)

def runTg (st : St τ) (g : γ) : St τ × γ × Option String :=
  runTgAux c o 100000000 st g

structure Result (γ : Type) where
  g : γ
  stopped : Option String

def runAll (m : Mem) (fresh : Mem → R Mem) (inits : Array Th) (tgs : Array (Nat × Array Th))
    (g : γ) : Result γ := Id.run do
  let start (ths : Array Th) (lin : Nat) (m : Mem) : St τ :=
    { ths := ths.map fun th => .fence 0 .monotonic 0 { g := th, o := o.init, lazy := false },
      mem := m, tg := lin, epoch := 0, log := #[], notes := #[], syncs := 0, cur := 0 }
  let mut m := m; let mut g := g
  for th in inits do
    let (st, g', why) := runTg c o (start #[th] 0 m) g
    g := g'
    if let some w := why then return { g, stopped := some s!"static initialiser: {w}" }
    m := st.mem
  for (lin, ths) in tgs do
    let m' ← match fresh m with | .ok m' => pure m' | .error f => return { g, stopped := some (faultText f) }
    let (st, g', why) := runTg c o (start ths lin m') (o.tgStart g)
    g := g'
    if why.isSome then return { g, stopped := why }
    m := st.mem
  return { g, stopped := none }

end

/-! ## Register maps per frame -/

abbrev Frames (α : Type) := List (Std.HashMap Nat α)

def Frames.get? {α : Type} : Frames α → Nat → Option α
  | f :: _, r => f.get? r
  | [], _ => none

def Frames.opnd? {α : Type} (fs : Frames α) : Opnd → Option α
  | .reg r => fs.get? r
  | .const _ => none

def Frames.set {α : Type} (fs : Frames α) (r : Nat) : Option α → Frames α
  | some a => match fs with | f :: rest => f.insert r a :: rest | [] => [({} : Std.HashMap Nat α).insert r a]
  | none => match fs with | f :: rest => f.erase r :: rest | [] => []

def Frames.moves {α : Type} (fs : Frames α) (op : POp) (pc' : Nat) : Frames α :=
  let edges : List Edge := match op with
    | .br e => [e] | .condbr _ t f => [t, f] | .switch _ d cs => d :: cs.toList.map (·.2) | _ => []
  match edges.find? (·.pc == pc') with
  | none => fs
  | some e => (e.moves.map fun (d, s) => (d, fs.opnd? s)).foldl (fun fs (d, a) => fs.set d a) fs

def Frames.track {α : Type} (fs : Frames α) (s : Step) (args : Array (Option α))
    (ret : Option α) : Frames α :=
  match s.ins.op with
  | .call .. =>
    if s.depth' != s.depth + 1 then fs else
    let callee := (List.range args.size).foldl (fun (m : Std.HashMap Nat α) i =>
      match args[i]! with | some a => m.insert (i + 1) a | none => m) {}
    callee :: (fs.set s.ins.dst none)
  | .ret _ =>
    if s.depth' + 1 != s.depth then fs else
    match fs with | _ :: rest => Frames.set rest s.rdst ret | [] => []
  | .br _ | .condbr .. | .switch .. => if s.ev then fs else fs.moves s.ins.op s.pc'
  | _ => fs

end AIRLean.Nan.Run
