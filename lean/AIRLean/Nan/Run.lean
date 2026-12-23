import AIRLean.Sem.Concrete
import AIRLean.Sem.GroupEval
import AIRLean.Sem.Tensor

/-!
# A launch run with an observer on every step

The searches of `airlean nan-origin --instr` (`Nan/BirthRun.lean`) and of `analyze
--precision` (`Nan/ShadowRun.lean`) watch every instruction of a launch: which made a NaN or Inf
from finite operands, and how far each float result is from its exact value. This module runs a
launch's threadgroups with evaluator threads (`Sem.GroupEval`, the concrete primitives) one
instruction at a time and hands each step to an observer (`Obs`): what the instruction read
before the step (`Step.vals`) and what it wrote (`Step.res`). The observer has a state per thread
(register shadows, one map per frame) and one for the run (what it found), threaded through the
threads in the order they run.

**Schedule.** As the finder's (`Sem.Finder`, `FT.lazy`) and `Machine.run_tg`: threads in index
order, each until it waits; a thread released by a barrier or a collective runs nothing until the
scheduler picks it. So the steps reach the observer in the interpreter's order, and so do the
witness threads it names.

**What stops a run.** A fault (out of bounds, division by zero, poison used, an unsupported
construct), the step budget, a spin-wait on another threadgroup and an observer that has seen
enough (`Obs.full`) end the whole run: what was observed until then is the result, with the
reason (`Result.stopped`). The interpreter goes on after a finding, so a run that stops at a
fault may have seen less than it; it never sees more.

Nothing here decides a verdict: the observations go to `nancheck` (`Nan/Birth.lean`,
`Nan/Precision.lean`), which decides what is reported.
-/

namespace AIRLean.Nan.Run
open AIRLean.IR AIRLean.Sem AIRLean.Sem.Eval AIRLean.Sem.Group

abbrev Th := GroupEval.Th Concrete.Priv

/-- What the evaluator and the scheduler need (`LeanEval.Case`). `prog` is run with
`yieldShared`. -/
structure Cfg where
  ops : Ops Concrete.Priv
  prog : Prog
  cd : GroupEval.Codec
  /-- Steps per thread. -/
  cap : Nat
  /-- Whether the instruction at a function's pc is approximate on these registers, where its
  operands decide it (`ApproxRules.approxAt`); `none`: `PI.note` says. -/
  approxAt : Nat → Nat → Array Val → Option Bool := fun _ _ _ => none

/-- A float min/max call whose only approximation is the back end's swap of a constant first
operand (`Concrete.swapsTie`): the interpreter computes the swap (`intrinsics._hw_minmax`), so
its result is approximate only where `Cfg.approxAt` says (a folded tie, `_folded_ties`). -/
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

/-- One step of a thread, as an observer sees it. -/
structure Step where
  ctx : ThreadCtx
  ins : PI
  /-- The values of the instruction's operands before the step (`opnds`). -/
  vals : Array Val
  /-- The frame's register for its result in the caller (`Thread.dst`), and the call depth
  before and after the step. -/
  rdst : Nat
  depth : Nat
  depth' : Nat
  /-- The pc after the step (the target of a branch). -/
  pc' : Nat
  /-- The step stopped the thread: an event for the scheduler (a shared access, a collective,
  a barrier, an atomic) or a fault. The result of a load or call event comes later. -/
  ev : Bool
  /-- The instruction's result (`ins.dst`) when it ran to completion in this frame; `unset`
  otherwise. -/
  res : Val
  /-- Its result is approximate, as the interpreter's taint says (`Cfg.approxAt`, else
  `PI.note` but for `swapOnly` and `sync` operations). -/
  approx : Bool
  /-- The step replaced an undef operand by zero (or froze one): `noteUndef` of the step. -/
  undef : Bool
  deriving Inhabited

/-- An observer: per-thread state `τ` (starting at `init`), the run's state `γ`. -/
structure Obs (τ γ : Type) where
  init : τ
  step : γ → τ → Step → γ × τ
  /-- Called when a collective (e.g. `simdgroup_matrix_8x8_multiply_accumulate`) completes for a
  thread with its result `res`. -/
  collResult : γ → τ → Step → Val → γ × τ := fun g th _ _ => (g, th)
  /-- Optional predicate reporting whether `n` bytes at `p` are tainted or generated
  (`BirthRun` supplies `G.tainted`; `ShadowRun` keeps the default `false`). -/
  memTainted : γ → Val → Nat → Bool := fun _ _ _ => false
  /-- Optional callback updating memory taint when a tensor op stores `n` bytes at `p`
  (`BirthRun` supplies `G.mark`; `ShadowRun` keeps the default no-op). -/
  memMark : γ → Val → Nat → Bool → γ := fun g _ _ _ => g
  /-- Optional predicate reporting whether any register operand of a tensor step is tainted or undef. -/
  argsTainted : γ → τ → Step → Bool := fun _ _ _ => false
  /-- Called when a Metal 4 `matmul2d` or `convolution2d` `run` finishes with the float values
  read, `(gpuVal, f64Ref)` output pairs, destination float kind, and whether any read byte or
  operand was tainted/generated. -/
  tensorResult : γ → τ → Step → String → Array Val → Array (Val × _root_.Float) →
    Option FKind → Bool → γ × τ := fun g th _ _ _ _ _ _ => (g, th)
  /-- Enough seen: the run stops. -/
  full : γ → Bool := fun _ => false
  /-- A threadgroup starts (its threadgroup memory and its threads' private memory are new). -/
  tgStart : γ → γ := id

/-- The operands of an instruction, in order (what `Step.vals` holds). -/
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

/-- A thread: the evaluator's, the observer's state, and whether it waits to be picked. -/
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

/-- A request of the evaluator's thread as one of `ot`: it waits to be picked once answered. -/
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

/-- The scheduler's `next` for threads it releases: they wait to be picked. -/
def lazyNext (ot : OT τ) : Yield (OT τ) Mem :=
  if ot.lazy then .fence 0 .monotonic 0 { ot with lazy := false }
  else .fault (.unsupported "a thread ran outside its turn") 0 ot

/-- The marker of a run stopped by its observer (`Obs.full`). -/
def fullMark : String := "observer: enough seen"

private def orunGo (fuel : Nat) (ot : OT τ) (g : γ) : Yield (OT τ) Mem × γ :=
  match fuel with
  | 0 => (.fault .budget 0 ot, g)
  | fuel + 1 =>
    let lim := match ot.g.stepCap with
      | some k => min k c.cap
      | none => c.cap
    if ot.g.t.steps ≥ lim then (.fault .budget 0 ot, g) else
    -- the thread and its memory are taken out of `ot`, so that the step updates them in place
    let t := ot.g.t
    -- the step's own notes: the thread's are set aside and given back after it
    let notes0 := t.notes
    let t := { t with notes := 0 }
    let pm := ot.g.pm
    let ot := { ot with g := { ot.g with t := default, pm := default } }
    let fn := c.prog.fns.getD t.fn default
    let ins := fn.code.getD t.pc default
    let vals := (opnds ins.op).map (fetch t.regs)
    let (ctx, rdst, depth, fn0) := (t.ctx, t.dst, t.depth, t.fn)
    -- Metal 4 tensor operations (`matmul2d`, `convolution2d`, strided private tensors) run via
    -- `Sem.Tensor` so `--births` and `--precision` observe them instead of failing as unsupported.
    if (match ins.op with
      | .ext name _ _ => Tensor.isTensor name && !PackedFloat.isPackedNumeric name
      | _ => false) then
      let name := match ins.op with | .ext n _ _ => n | _ => ""
      let stp : Step := { ctx, ins, vals, rdst, depth, depth' := depth, pc' := t.pc + 1,
                          ev := true, res := unset, approx := false, undef := false }
      let t := { t with notes := notes0 ||| t.notes, steps := t.steps + 1 }
      let ot' : OT τ := { ot with g := { ot.g with t, pm }, pending := some stp, tens := true }
      if name.startsWith (Tensor.MM ++ "run") || name.startsWith (Tensor.CONV ++ "run_") then
        (.coll ins.line 0 { kind := .any } #[] ot' (fun x _ => x), g)
      else
        (.fence 0 .monotonic 0 ot', g)
    else
    -- a collective, an atomic, a barrier: the scheduler computes the result, which the
    -- interpreter does not take as approximate
    let approx := !(ins.op matches .sync ..) &&
      (c.approxAt t.fn t.pc t.regs).getD (ins.note &&& noteApprox != 0 && !swapOnly ins)
    let after (t' : Thread) (ev : Bool) : Step :=
      let res := if ins.dst != 0 && !ev && t'.depth == depth && t'.fn == fn0 then t'.regs.getD ins.dst unset
        else unset
      { ctx, ins, vals, rdst, depth, depth' := t'.depth, pc' := t'.pc, ev, res, approx,
        undef := t'.notes &&& noteUndef != 0 }
    match Eval.step c.ops c.prog GroupEval.noHook t pm () with
    | .next t' pm' _ =>
      let (g, oo) := o.step g ot.o (after t' false)
      let t' := { t' with notes := notes0 ||| t'.notes }
      let ot := { ot with g := { ot.g with t := t', pm := pm' }, o := oo }
      if o.full g then (.fault (.unsupported fullMark) 0 ot, g) else orunGo fuel ot g
    | .stop e t' pm' _ =>
      let stp := after t' true
      let (g, oo) := o.step g ot.o stp
      let t' := { t' with notes := notes0 ||| t'.notes }
      let ot := { ot with g := { ot.g with t := t', pm := pm' }, o := oo }
      if o.full g then (.fault (.unsupported fullMark) 0 ot, g) else
      match GroupEval.request (M := Mem) c.ops c.cd ot.g e with
      | .inl y => (lift ot (some stp) y, g)
      | .inr th => orunGo fuel { ot with g := th } g

/-- Run thread `ot` one observed step at a time to its next request. -/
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

/-- A fault in words. -/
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

/-- State for running Metal 4 tensor operations (`Sem.Tensor`) inside `Nan.Run`. -/
structure NanTS (τ γ : Type) where
  ots : Std.HashMap Nat (OT τ)
  mem : Mem
  g : γ
  reads : Array Val := #[]
  readTainted : Bool := false
  dstFk : Option FKind := none

def nanTPort : Tensor.Port (NanTS τ γ) where
  ld j line p _ ty := do
    let s ← get
    let some ot := s.ots.get? j | Tensor.fb "a tensor operation's thread"
    let .ptr sp q := p | Tensor.fb s!"a tensor address at line {line}"
    let isPriv := ot.g.pm.base ≤ q.alloc && q.alloc < ot.g.pm.base + Concrete.privMax
    let v ← if isPriv then
        match c.ops.load ot.g.pm ty (.ptr 0 q) none with
        | .ok v => pure v
        | .error f => Tensor.fb s!"a tensor access of thread memory at line {line}: {faultText f}"
      else
        if q.off < 0 then Tensor.fb s!"negative tensor offset at line {line}"
        let l : Loc := { alloc := q.alloc, off := q.off.toNat, space := if sp == 0 then 1 else sp }
        match Concrete.bytes.load s.mem l (c.cd.size ty) with
        | .error f => Tensor.fb s!"{faultText f} at line {line}"
        | .ok bs => match c.cd.dec ty bs with
          | .ok v => pure v
          | .error f => Tensor.fb s!"{faultText f} at line {line}"
    let rt := o.memTainted s.g p (c.cd.size ty)
    let reads := if v matches .flt .. || v matches .vec .. then s.reads.push v else s.reads
    set { s with reads, readTainted := s.readTainted || rt }
    pure (v, {})
  st j line p _ ty v _ := do
    let s ← get
    let some ot := s.ots.get? j | Tensor.fb "a tensor operation's thread"
    let .ptr sp q := p | Tensor.fb s!"a tensor address at line {line}"
    let fk? := match v with | .flt fk _ => some fk | _ => none
    let isPriv := ot.g.pm.base ≤ q.alloc && q.alloc < ot.g.pm.base + Concrete.privMax
    let g' := o.memMark s.g p (c.cd.size ty) (s.readTainted || hasUndef v)
    if isPriv then
      match c.ops.store ot.g.pm ty v (.ptr 0 q) none with
      | .ok pm =>
        set { s with ots := s.ots.insert j { ot with g := { ot.g with pm } },
                     g := g', dstFk := s.dstFk <|> fk? }
      | .error f => Tensor.fb s!"a tensor access of thread memory at line {line}: {faultText f}"
    else
      if q.off < 0 then Tensor.fb s!"negative tensor offset at line {line}"
      match c.cd.enc ty v with
      | .error f => Tensor.fb s!"{faultText f} at line {line}"
      | .ok bs =>
        let l : Loc := { alloc := q.alloc, off := q.off.toNat, space := if sp == 0 then 1 else sp }
        match Concrete.bytes.store s.mem l bs with
        | .ok m => set { s with mem := m, g := g', dstFk := s.dstFk <|> fk? }
        | .error f => Tensor.fb s!"{faultText f} at line {line}"
  edge _ _ _ := pure ()

def advanceTensor (ot : OT τ) (v? : Option Val) : OT τ :=
  let t := ot.g.t
  let fn := c.prog.fns.getD t.fn default
  let ins := fn.code.getD t.pc default
  let regs := match v? with
    | some v => if ins.dst != 0 then t.regs.set! ins.dst v else t.regs
    | none => t.regs
  { ot with g := { ot.g with t := { t with pc := t.pc + 1, regs } },
            tens := false, pending := none }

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
  match (Tensor.anyCall (nanTPort c o) j call).run ts0 with
  | .ok v? ts =>
    let ot1 := advanceTensor c (ts.ots.getD j s) (v?.map (·.1))
    let stp' := { stp with ev := false, res := (v?.map (·.1)).getD unset,
                           approx := stp.approx || ts.readTainted }
    let (g', oo) := o.step ts.g ot1.o stp'
    pure ({ ot1 with o := oo }, { st with mem := ts.mem }, g')
  | .error (.fallback w) _ | .error (.stop w) _ => throw w

def nanTensorRun (st : St τ) (g : γ) : Except String (Option (St τ × γ)) := do
  let mut first? : Option (Nat × Nat × String × Bool) := none
  for h : j in [0:st.ths.size] do
    if let .coll site _ _ _ s _ := st.ths[j] then
      if s.tens then
        if let some stp := s.pending then
          let name := match stp.ins.op with | .ext n _ _ => n | _ => ""
          let whole := name.startsWith (Tensor.CONV ++ "run_") ||
            !(Tensor.runScopeArg? name stp.vals matches some (.int _ 32))
          first? := some (j, site, name, whole)
          break
  let some (j0, site, name, whole) := first? | return none
  let mut js : List Nat := []
  for h : j in [0:st.ths.size] do
    if let .coll s0 _ _ _ ot _ := st.ths[j] then
      if ot.tens && s0 == site && (whole || j / Tensor.SIMD == j0 / Tensor.SIMD) then
        js := js ++ [j]
  if js.isEmpty then return none
  let mut ots : Std.HashMap Nat (OT τ) := {}
  let mut ls : Array Tensor.Lane := #[]
  let mut leadStep : Step := default
  for j in js do
    if let .coll _ _ _ _ ot _ := st.ths[j]! then
      ots := ots.insert j ot
      if j == j0 then
        if let some stp := ot.pending then leadStep := stp
      let args := (ot.pending.map (·.vals)).getD #[]
      ls := ls.push { j, lane := ot.g.t.ctx.tidx % Tensor.SIMD, tidx := ot.g.t.ctx.tidx,
                      args, shs := args.map fun _ => {} }
  let initTainted := ls.any fun l =>
    match ots.get? l.j with
    | some ot => match ot.pending with
      | some stp => o.argsTainted g ot.o stp
      | none => false
    | none => false
  let nargs := (ls[0]?.map (·.args.size)).getD 0
  let run : Tensor.TM (NanTS τ γ) (Array (Val × _root_.Float)) ←
    match Tensor.convRun? name nargs, Tensor.runSlots name nargs with
    | some (ta, tw, td, coop), _ => pure (Tensor.runConvWithRef (nanTPort c o) ta tw td coop site ls)
    | none, some (ops, slots, v2) => pure (Tensor.runMatmulWithRef (nanTPort c o) ops slots v2 site ls)
    | none, none => throw s!"tensor run {name}"
  match run.run { ots, mem := st.mem, g, readTainted := initTainted } with
  | .error (.fallback w) _ | .error (.stop w) _ => throw w
  | .ok pairs ts =>
    let lead := ts.ots.getD j0 default
    let (g', oo) := o.tensorResult ts.g lead.o leadStep name ts.reads pairs ts.dstFk ts.readTainted
    let mut ths := st.ths
    for j in js do
      let ot := ts.ots.getD j default
      let ot := if j == j0 then { ot with o := oo } else ot
      let ot' := { advanceTensor c ot none with lazy := true }
      ths := ths.set! j (lazyNext ot')
    return some ({ st with ths, mem := ts.mem, cur := 0 }, g')

/-- Thread `j` makes its request: the scheduler answers it, then the thread runs to its next
one. -/
def act (st : St τ) (g : γ) (j : Nat) : Except String (St τ × γ) :=
  let run (s : OT τ) (st : St τ) (g : γ) : Except String (St τ × γ) :=
    let (y, g) := orun c o { s with lazy := false } g
    .ok ({ st with ths := st.ths.set! j y }, g)
  let y := st.ths[j]!
  let st := { st with ths := st.ths.set! j default, cur := j }
  let mem := Concrete.bytes
  match y with
  | .fence _ _ _ s =>
    if s.tens then
      match nanTensorStep c o st g j s with
      | .ok (s', st', g') =>
        if o.full g' then .error fullMark else run s' st' g'
      | .error w => .error w
    else run s st g
  | .load l n line s k => match mem.load st.mem l n with
    | .ok bs => run (k s bs) st g
    | .error f => .error s!"{faultText f} at line {line}"
  | .store l bs line s => match mem.store st.mem l bs with
    | .ok m => run s { st with mem := m } g
    | .error f => .error s!"{faultText f} at line {line}"
  | .atomic l n upd _ _ line s k => match mem.load st.mem l n with
    | .error f => .error s!"{faultText f} at line {line}"
    | .ok old => match upd old with
      | none => run (k s old) st g
      | some new =>
        if new.size ≠ n then .error "atomic result of another size" else
        match mem.store st.mem l new with
        | .ok m => run (k s old) { st with mem := m } g
        | .error f => .error s!"{faultText f} at line {line}"
  | .fault f line _ => .error (if line == 0 then faultText f else s!"{faultText f} at line {line}")
  | _ => .error "bad choice"

private def runTgAux (fuel : Nat) (st : St τ) (g : γ) : St τ × γ × Option String :=
  match fuel with
  | 0 => (st, g, some "the step budget")
  | fuel + 1 =>
    match Group.firstFrom st.ths st.cur with
    | some j => match act c o st g j with
      | .ok (st, g) => runTgAux fuel st g
      | .error w => (st, g, some w)
    | none =>
      if let some st := Group.wake lazyNext Concrete.bytes st then runTgAux fuel st g else
      if st.ths.any (·.isColl) then
        match nanTensorRun c o st g with
        | .ok (some (st', g')) =>
          if o.full g' then (st', g', some fullMark) else runTgAux fuel st' g'
        | .error w => (st, g, some s!"tensor: {w}")
        | .ok none =>
          match Group.fireRound lazyNext st with
          | .ok st => runTgAux fuel st g
          | .error (.fault _ _ _ f, st) => (st, g, some s!"collective: {faultText f}")
          | .error (_, st) => (st, g, some "collective: bad choice")
      else if st.ths.any (·.isSpin) then (st, g, some "a spin-wait on another threadgroup")
      else if st.ths.all (·.isDone) then (st, g, none)
      else match Group.fireBarrier lazyNext st with
        | .ok st => runTgAux fuel st g
        | .error (.fault _ _ _ f, st) => (st, g, some s!"barrier: {faultText f}")
        | .error (_, st) => (st, g, some "barrier: bad choice")

/-- Run a threadgroup to its end (`Machine.run_tg`); the reason when the run stops early. -/
def runTg (st : St τ) (g : γ) : St τ × γ × Option String :=
  runTgAux c o 100000000 st g

/-- What a run gives: the observer's state, and why the run stopped early (`none`: it ran every
threadgroup to its end; `fullMark`: the observer had seen enough). -/
structure Result (γ : Type) where
  g : γ
  stopped : Option String

/-- Run the static initialisers `inits` (one thread each), then the threadgroups `tgs` (linear
index, start states) one after another on memory `m`; `fresh` gives a threadgroup its
threadgroup memory. -/
def runAll (m : Mem) (fresh : Mem → R Mem) (inits : Array Th) (tgs : Array (Nat × Array Th))
    (g : γ) : Result γ := Id.run do
  let start (ths : Array Th) (lin : Nat) (m : Mem) : St τ :=
    { ths := ths.map fun th => .fence 0 .monotonic 0 { g := th, o := o.init, lazy := false },
      mem := m, tg := lin, epoch := 0, log := #[], notes := #[], syncs := 0, cur := 0 }
  let mut m := m
  let mut g := g
  for th in inits do
    let (st, g', why) := runTg c o (start #[th] 0 m) g
    g := g'
    if let some w := why then return { g, stopped := some s!"static initialiser: {w}" }
    m := st.mem
  for (lin, ths) in tgs do
    let m' ← match fresh m with
      | .ok m' => pure m'
      | .error f => return { g, stopped := some (faultText f) }
    let (st, g', why) := runTg c o (start ths lin m') (o.tgStart g)
    g := g'
    if why.isSome then return { g, stopped := why }
    m := st.mem
  return { g, stopped := none }

end

/-! ## Register maps per frame -/

/-- One map per frame of a thread, the innermost first (a register's value in an observer:
a shadow, a taint). -/
abbrev Frames (α : Type) := List (Std.HashMap Nat α)

def Frames.get? {α : Type} (fs : Frames α) (r : Nat) : Option α :=
  match fs with
  | f :: _ => f.get? r
  | [] => none

/-- The value of operand `x` in the innermost frame (`none` for a constant). -/
def Frames.opnd? {α : Type} (fs : Frames α) : Opnd → Option α
  | .reg r => fs.get? r
  | .const _ => none

def Frames.set {α : Type} (fs : Frames α) (r : Nat) : Option α → Frames α
  | some a => match fs with
    | f :: rest => f.insert r a :: rest
    | [] => [({} : Std.HashMap Nat α).insert r a]
  | none => match fs with
    | f :: rest => f.erase r :: rest
    | [] => []

/-- The phi moves of the edge a branch took (to `pc'`), in parallel: every source is read
before a destination is written. -/
def Frames.moves {α : Type} (fs : Frames α) (op : POp) (pc' : Nat) : Frames α :=
  let edges : List Edge := match op with
    | .br e => [e]
    | .condbr _ t f => [t, f]
    | .switch _ d cs => d :: cs.toList.map (·.2)
    | _ => []
  match edges.find? (·.pc == pc') with
  | none => fs
  | some e =>
    let new := e.moves.map fun (d, s) => (d, fs.opnd? s)
    new.foldl (fun fs (d, a) => fs.set d a) fs

/-- The frame bookkeeping of a step: a call of a defined function enters a frame (`args`: the
parameters' values) and its caller's result register is written later; a return leaves it,
writing `ret` to that register; a branch makes its phi moves. Other steps keep the frames. -/
def Frames.track {α : Type} (fs : Frames α) (s : Step) (args : Array (Option α))
    (ret : Option α) : Frames α :=
  match s.ins.op with
  | .call .. =>
    if s.depth' != s.depth + 1 then fs else
    let callee := (List.range args.size).foldl (fun (m : Std.HashMap Nat α) i =>
      match args[i]! with
      | some a => m.insert (i + 1) a
      | none => m) {}
    callee :: (fs.set s.ins.dst none)
  | .ret _ =>
    if s.depth' + 1 != s.depth then fs else
    match fs with
    | _ :: rest => Frames.set rest s.rdst ret
    | [] => []
  | .br _ | .condbr .. | .switch .. => if s.ev then fs else fs.moves s.ins.op s.pc'
  | _ => fs

end AIRLean.Nan.Run
