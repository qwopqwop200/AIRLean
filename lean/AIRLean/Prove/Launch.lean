import AIRLean.Prove.Spec
import AIRLean.Prove.SweepDisjointDefs
import AIRLean.Sem.ApproxRules
import AIRLean.Sem.GroupEval
import Std.Data.HashSet

/-!
# The launch of a prove run

`setup` lays out memory as `lake exe airlean-bin leaneval` does (`Machine.setup`: globals by line, the
threadgroup arguments, then the buffers in argument order), with the spec's buffers bound by
their `[[buffer(n)]]` index. `symLaunch` evaluates the launch symbolically (`Prove.runGroup`);
`concreteRun` runs it with `Sem.GroupEval` threads and the concrete primitives under the default
schedule of `Sem.Group`, threadgroup after threadgroup: the semantics a prove run is checked
against. `Dag.evalC` gives every node its value for concrete memory, the opaque nodes the value
of their operation (`Opq.eval`).
-/

namespace AIRLean.Prove
open AIRLean.Symb AIRLean.IR AIRLean.Sem AIRLean.Sem.Eval
open AIRLean.Sem.Group (Loc)

/-- A kernel parameter's value: fixed, or a builtin computed per thread. -/
inductive KArg where
  | val (v : Val)
  | builtin (name : String) (ty : Ty)

structure Setup where
  mem : Mem := {}
  globals : Std.HashMap String Val := {}
  tgAllocs : Array Nat := #[]
  /-- The spec's backing (non-aliased) buffers: name, address space, allocation id. -/
  bufAt : Array (Buf × Nat × Nat) := #[]
  /-- Aliased view buffers (`alias VIEW = BASE + OFF`): view buf, address space, base allocation id, byte offset. -/
  aliasAt : Array (Buf × Nat × Nat × Nat) := #[]

def Setup.alloc (s : Setup) (kind : AllocKind) (as size : Nat) (init : Option ByteArray := none)
    (name : String := "") : Setup × Ptr :=
  let (m, p) := s.mem.alloc kind as size init name
  ({ s with mem := m }, p)

def okR {α : Type} (r : R α) : Except String α :=
  match r with
  | .ok x => .ok x
  | .error f => .error s!"{reprStr f}"

/-- Globals (`Machine.setup`): ids in source order, then the initialisers. Function constants
listed in `mod.functionConstants` are initialised from `fcs` (index -> little-endian raw bytes). -/
def setupGlobals (mod : Module) (L : Layout) (ops : Ops Concrete.Priv)
    (fcs : Std.HashMap Nat ByteArray := {}) : Except String Setup := do
  let gs := mod.globals.toArray.qsort fun a b =>
    a.line < b.line || (a.line == b.line && a.name < b.name)
  let mut s : Setup := {}
  for g in gs do
    if g.name.startsWith "llvm." then continue
    if let .func .. := L.resolve g.ty then continue
    let .ok i := L.info g.ty | continue
    if g.as == 3 then
      let (s', p) := s.alloc .threadgroup 3 i.alloc (name := s!"@{g.name}")
      s := { s' with globals := s'.globals.insert g.name (.ptr 3 p),
                     tgAllocs := s'.tgAllocs.push p.alloc }
    else
      let (s', p) := s.alloc .global g.as i.alloc (name := s!"@{g.name}")
      s := { s' with globals := s'.globals.insert g.name (.ptr g.as p) }
  let gv (n : String) : Option Val :=
    s.globals.get? n <|> (if (mod.function? n).isSome then some (.ptr 0 Ptr.null) else none)
  for g in gs do
    let some (.ptr _ p) := s.globals.get? g.name | continue
    if g.as == 3 then continue
    let fc := mod.functionConstants.find? (·.global == some g.name)
    if let some fci := fc then
      let some idx := fci.index | throw s!"function constant {g.name} has no index"
      let some raw := fcs.get? idx
        | throw s!"function constant {idx} ({g.name}) is not given (pass --fc {idx}=TYPE:VALUE)"
      let n := (← okR (L.info g.ty)).size
      if raw.size != n then
        throw s!"function constant {idx} ({g.name}): expected {n} bytes, got {raw.size}"
      let v ← okR (L.decode g.ty raw ⟨Array.replicate n stInit⟩ 0)
      s := { s with mem := ← okR (Mem.store L s.mem g.ty v p) }
    else if g.externallyInitialized then
      throw s!"externally initialised global {g.name}"
    else if let some init := g.init then
      let v ← okR (Eval.constVal ops mod gv 64 init)
      s := { s with mem := ← okR (Mem.store L s.mem g.ty v p) }
  pure s

/-- Resolve an alias chain `view -> base + off` within `fuel` steps, rejecting cycles. -/
private def resolveAliasChain (amap : Std.HashMap String (String × Nat)) :
    Nat → String → Nat → Except String (String × Nat)
  | 0, name, _ => .error s!"alias cycle involving buffer {name}"
  | fuel + 1, name, acc =>
    match amap.get? name with
    | none => .ok (name, acc)
    | some (base, off) => resolveAliasChain amap fuel base (acc + off)

/-- The kernel's arguments: threadgroup memory first, then the buffers, as the spec binds them. -/
def setupArgs (sp : Spec) (E : Env) (mod : Module) (L : Layout) (kfn : Function) (ki : KernelInfo)
    (s : Setup) : Except String (Setup × Array KArg) := do
  let params := kfn.params.toArray
  let mut args : Array KArg := #[]
  for p in params do
    args := args.push (.val (← okR (Eval.build mod zeroLeaf 32 p.ty)))
  let mut s := s
  -- Validate `alias VIEW = BASE + BYTE_OFFSET` declarations up front.
  -- When `VIEW` is a declared `buffer` slot, it is bound to `BASE`'s backing allocation at offset
  -- `BYTE_OFFSET` (catching cross-binding races). When `VIEW` is a logical alias not bound to a
  -- separate `buffer` slot, it is accepted after validating that `BASE` exists and is acyclic.
  let mut rawAlias : Std.HashMap String (String × Nat) := {}
  for (viewName, baseName, byteOff) in sp.aliases do
    unless sp.bufs.any (·.name == baseName) || sp.aliases.any (·.1 == baseName) do
      throw s!"alias {viewName} = {baseName} + {byteOff}: unknown base buffer {baseName}"
    if viewName == baseName then
      throw s!"alias {viewName} = {baseName} + {byteOff}: buffer cannot alias itself"
    if rawAlias.contains viewName then
      throw s!"alias {viewName}: declared twice"
    if let some vb := sp.bufs.find? (·.name == viewName) then
      if vb.fixed.isSome then
        throw s!"alias {viewName}: aliased view buffer cannot have fixed contents"
    rawAlias := rawAlias.insert viewName (baseName, byteOff)
  let mut resolvedAlias : Std.HashMap String (String × Nat) := {}
  for (viewName, _, _) in sp.aliases do
    let (rootName, totalOff) ← resolveAliasChain rawAlias (sp.aliases.length + 1) viewName 0
    let some bb := sp.bufs.find? (·.name == rootName)
      | throw s!"alias {viewName}: unknown base buffer {rootName}"
    let baseBytes := bb.count * bb.ty.size
    if let some vb := sp.bufs.find? (·.name == viewName) then
      let viewBytes := vb.count * vb.ty.size
      unless totalOff + viewBytes ≤ baseBytes do
        throw s!"alias {viewName} = {rootName} + {totalOff}: exceeds base buffer {rootName} size ({baseBytes} bytes)"
      resolvedAlias := resolvedAlias.insert viewName (rootName, totalOff)
    else
      unless totalOff ≤ baseBytes do
        throw s!"alias {viewName} = {rootName} + {totalOff}: offset exceeds base buffer {rootName} size ({baseBytes} bytes)"
  let mut bufs : Array KernelArg := #[]
  let mut activeTg : Std.HashSet Nat := {}
  let mut activeBuf : Std.HashSet Nat := {}
  for ka in ki.args do
    if !ka.unused then
      match ka.kind with
      | .threadgroup => activeTg := activeTg.insert (ka.location.getD 0)
      | .buffer => activeBuf := activeBuf.insert (ka.location.getD 0)
      | _ => pure ()
  let mut seenTg : Std.HashSet Nat := {}
  let mut seenBuf : Std.HashSet Nat := {}
  let mut tgBySlot : Std.HashMap Nat Ptr := {}
  let mut bufBySlot : Std.HashMap Nat Ptr := {}
  let mut baseByName : Std.HashMap String (Nat × Ptr) := {}
  let mut aliasedBufs : Array (KernelArg × Nat × Nat × Buf) := #[]
  for ka in ki.args do
    let some p := params[ka.index]? | throw "kernel argument index"
    match ka.kind with
    | .buffer => bufs := bufs.push ka
    | .threadgroup =>
      let idx := ka.location.getD 0
      if ka.unused && activeTg.contains idx then continue
      let size := sp.tgmem.find? (·.1 == idx) |>.map (·.2)
      if size.isNone && ka.unused then continue
      if !ka.unused then
        if seenTg.contains idx then
          throw s!"duplicate active threadgroup_memory {idx} argument"
        seenTg := seenTg.insert idx
      let some size := size | throw s!"threadgroup_memory {idx} is not given"
      let as := match L.resolve p.ty with | .ptr _ as => as | _ => 3
      match tgBySlot.get? idx with
      | some q => args := args.set! ka.index (.val (.ptr as q))
      | none =>
        let (s', q) := s.alloc .threadgroup 3 size (name := s!"threadgroup({idx})")
        s := { s' with tgAllocs := s'.tgAllocs.push q.alloc }
        tgBySlot := tgBySlot.insert idx q
        args := args.set! ka.index (.val (.ptr as q))
    | .builtin => args := args.set! ka.index (.builtin (ka.builtin.getD "") (L.resolve p.ty))
    | _ => if !ka.unused then throw s!"kernel argument {ka.name} of an unsupported kind"
  -- Pass 1: allocate backing (non-aliased) buffers.
  for ka in bufs do
    let p := params[ka.index]!
    let as := match L.resolve p.ty with | .ptr _ as => as | _ => 1
    let idx := ka.location.getD 0
    if ka.unused && activeBuf.contains idx then continue
    if !ka.unused then
      if seenBuf.contains idx then
        throw s!"duplicate active buffer({idx}) argument"
      seenBuf := seenBuf.insert idx
    match sp.bufs.find? (·.slot == idx) with
    | none =>
      if ka.unused then continue
      throw s!"buffer({idx}) ({ka.name}) is not in the spec"
    | some b =>
      if resolvedAlias.contains b.name then
        aliasedBufs := aliasedBufs.push (ka, as, idx, b)
      else
        match bufBySlot.get? idx with
        | some q => args := args.set! ka.index (.val (.ptr as q))
        | none =>
          let data ← fixedBytes E b
          let (s', q) := s.alloc (.buffer idx) as (b.count * b.ty.size) data (name := b.name)
          s := { s' with bufAt := s'.bufAt.push (b, as, q.alloc) }
          bufBySlot := bufBySlot.insert idx q
          baseByName := baseByName.insert b.name (as, q)
          args := args.set! ka.index (.val (.ptr as q))
  -- Pass 2: bind aliased view buffers to their base buffer's backing allocation + byte offset.
  for (ka, as, idx, b) in aliasedBufs do
    let some (rootName, totalOff) := resolvedAlias.get? b.name
      | throw s!"alias {b.name}: internal resolution error"
    let some (baseAs, baseQ) := baseByName.get? rootName
      | throw s!"alias {b.name} = {rootName} + {totalOff}: base buffer {rootName} is not bound by kernel"
    unless as == baseAs do
      throw s!"alias {b.name}: address space {as} differs from base buffer {rootName} ({baseAs})"
    match bufBySlot.get? idx with
    | some q => args := args.set! ka.index (.val (.ptr as q))
    | none =>
      let q : Ptr := { alloc := baseQ.alloc, off := baseQ.off + (totalOff : Int) }
      s := { s with aliasAt := s.aliasAt.push (b, as, baseQ.alloc, totalOff) }
      bufBySlot := bufBySlot.insert idx q
      args := args.set! ka.index (.val (.ptr as q))
  for b in sp.bufs do
    unless s.bufAt.any (·.1.name == b.name) || s.aliasAt.any (·.1.name == b.name) do
      throw s!"buffer {b.name}: no argument of the kernel is [[buffer({b.slot})]]"
  pure (s, args)

/-- Everything a prove run needs about the kernel and its launch. -/
structure Ctx where
  spec : Spec
  mod : Module
  L : Layout
  ftz : Bool
  prog : Eval.Prog
  kfi : Nat
  setup : Setup
  args : Array KArg
  cap : Nat
  /-- The threadgroups: coordinates and size. -/
  groups : Array (Dim3 × Dim3)
  tpg : Dim3
  /-- The spec's environment with its constants. -/
  env : Env
  /-- Per-`(fn, pc)` symbolic loop unroll bound (`V39-unroll`). -/
  maxUnroll : Nat := 32
  /-- Per-instruction runtime approximation rules (`ApproxRules.withRules`). -/
  approxRules : Array (Array ApproxRules.ARule) := #[]

/-- An environment of the spec with its constants, without memory. -/
def baseEnv (sp : Spec) (ftz : Bool) : Except String Env := do
  let mut E : Env :=
    { bufs := sp.bufs, allocOf := fun _ => none, byte := fun _ _ => throw "no memory", ftz }
  for (x, e) in sp.consts do
    match (elabE E e).run default with
    | .ok (⟨.int w s, .imm v⟩, _) => E := { E with vars := (x, .int w s, v) :: E.vars }
    | .ok _ => throw s!"const {x}: not an integer constant"
    | .error err => throw s!"const {x}: {err}"
  pure E

abbrev Th := GroupEval.Th Concrete.Priv
abbrev GSt := Group.St Th Mem

def mkThread (t : Thread) (j : Nat) : Th := { t, pm := { base := 2 ^ 23 + Concrete.privMax * j } }

/-- Did the thread use a value the semantics leaves open: undef, an approximate float result,
an uninitialised byte of shared or private memory, or a collective's inactive lane or undef
operand? -/
def Th.unsure (th : Th) : Bool :=
  th.t.notes &&& (noteUndef ||| noteApprox) != 0 ||
    !(th.uninit.isEmpty && th.inactive.isEmpty && th.approx.isEmpty)

/-- Shared memory for `concreteRun`: like `Concrete.bytes`, except runtime writes to read-only
constant memory (`as == 2`) fault with `.constWrite`. -/
def kernelBytes : Group.Mem Mem where
  load := Concrete.bytes.load
  store m l bs := do
    if l.space == 2 || l.space == 6 || (m.get? l.alloc).any (·.as == 2) then
      throw (.constWrite l.alloc (l.off : Int) bs.size)
    Concrete.bytes.store m l bs

/-- Did a private load of `ty` from `ptr` read any uninitialised byte? -/
private def privLoadUninit (L : Layout) (pm : Concrete.Priv) (ty : Ty) (ptr : Val) : Bool :=
  match ptr with
  | .ptr _ p =>
    match pm.loc p >>= Mem.load L pm.mem ty with
    | .ok (_, true) => true
    | _ => false
  | _ => false

/-- Step the evaluator like `Eval.runEvent`, additionally checking `ApproxRules.approxAt` on each
step (for runtime-conditional rules such as `udiv`/`urem` in `[2^32 - 128, 2^32)`) and recording
private uninitialised reads in `un`. -/
private def runEventProve (L : Layout) (ftz : Bool) (ops : Ops Concrete.Priv) (q : Eval.Prog)
    (approxRules : Array (Array ApproxRules.ARule)) :
    Nat → Thread → Concrete.Priv → Array Nat → ThreadEvent × Thread × Concrete.Priv × Array Nat
  | 0, t, pm, un => (.fault .budget 0, t, pm, un)
  | n + 1, t, pm, un =>
    let ins? := (q.fns[t.fn]?).bind (·.code[t.pc]?)
    let approxHit := ApproxRules.approxAt ftz approxRules t.fn t.pc t.regs == some true
    let privUn := match ins? with
      | some ins =>
        match ins.op with
        | .load ty a _ =>
          match Eval.address (Eval.fetch t.regs a) with
          | .ok ptr => !q.shared ptr && privLoadUninit L pm ty ptr
          | .error _ => false
        | .ext name _ args =>
          if name.startsWith "llvm.memcpy" || name.startsWith "llvm.memmove" then
            let vs := args.map (Eval.fetch t.regs)
            if !q.yieldShared || !vs.any q.shared then
              match GroupEval.natArg vs[2]? with
              | some len =>
                len > 0 && privLoadUninit L pm (GroupEval.bytesTy len) (vs.getD 1 default)
              | none => false
            else false
          else false
        | _ => false
      | none => false
    let un' := match ins? with
      | some ins => if privUn then un.push ins.line else un
      | none => un
    match Eval.step ops q GroupEval.noHook t pm () with
    | .next t' pm' () =>
      let t' := if approxHit then { t' with notes := t'.notes ||| Eval.noteApprox } else t'
      runEventProve L ftz ops q approxRules n t' pm' un'
    | .stop e t' pm' () =>
      let t' := if approxHit then { t' with notes := t'.notes ||| Eval.noteApprox } else t'
      (e, t', pm', un')

/-- Scheduler transition for `concreteRun` and `runStaticInits`: like `GroupEval.next`, but
checks `ApproxRules.approxAt` at runtime and records private uninitialised reads in `Th.uninit`. -/
private def proveNext (L : Layout) (ftz : Bool) (ops : Ops Concrete.Priv) (p : Eval.Prog)
    (cd : GroupEval.Codec) (approxRules : Array (Array ApproxRules.ARule)) (cap : Nat) :
    Th → Group.Yield Th Mem :=
  go { p with yieldShared := true } (cap + 1)
where
  go (q : Eval.Prog) : Nat → Th → Group.Yield Th Mem
    | 0, th => .fault .budget 0 th
    | k + 1, th =>
      if th.spinning then
        match th.poll with
        | some r => .spin r.loc r.val r.line { th with spinning := false }
        | none => .fault (.unsupported "spin without a poll") 0 th
      else
      match th.stage with
      | .run =>
        let ⟨t, pm, st, ina, apx, un, pl, sp, off, sc, aw⟩ := th
        let lim := match sc with
          | some c => min c cap
          | none => cap
        let (e, t, pm, un) := runEventProve L ftz ops q approxRules (lim - t.steps) t pm un
        let un := match e with
          | .call name _ vs line =>
            if name.startsWith "llvm.memcpy" || name.startsWith "llvm.memmove" then
              match GroupEval.natArg vs[2]? with
              | some len =>
                let dst := vs.getD 0 default
                let src := vs.getD 1 default
                if len > 0 && GroupEval.sharedPtr cd dst && !GroupEval.sharedPtr cd src &&
                    privLoadUninit L pm (GroupEval.bytesTy len) src then
                  un.push line
                else un
              | none => un
            else un
          | _ => un
        match GroupEval.request ops cd ⟨t, pm, st, ina, apx, un, pl, sp, off, sc, aw⟩ e with
        | .inl y => y
        | .inr th' => go q k th'
      | .cas l w exp new expAt ord sc line =>
        GroupEval.pollY (GroupEval.casY ops cd th l w exp new expAt ord sc line)
      | .back expAt old w line =>
        .store expAt old line (GroupEval.resumed th (some (.int w (GroupEval.leWord old))))
      | .casF l fk exp new expAt ord sc line =>
        GroupEval.pollY (GroupEval.casFY ops cd th fk l
          (GroupEval.leWord (GroupEval.dataOf (fk.bits / 8) exp))
          (GroupEval.leWord new) expAt ord sc line)
      | .backF expAt old fk line =>
        .store expAt old line (GroupEval.resumed th (some (.flt fk (GroupEval.leWord old))))
      | .stores ss line => match GroupEval.storesY th line ss with
        | .inl y => y
        | .inr th' => go q k th'
      | .storesRet ss line ret => match GroupEval.storesYRet th line ret ss with
        | .inl y => y
        | .inr th' => go q k th'
      | .mload ety n line ls got =>
        match ls with
        | l :: rest => .load l (cd.size ety) line th fun th bs =>
          let th := GroupEval.got cd th line (cd.size ety) bs
          match cd.dec ety bs with
          | .ok v => { th with stage := .mload ety n line rest (got.push v) }
          | .error f => GroupEval.failed th f line
        | [] => go q k (GroupEval.resumed th (some (.vec (got ++ Array.replicate (n - got.size) (.undef ety)))))
      | .fail f line => .fault f line th

private def runTgAux (fuel : Nat) (nx : Th → Group.Yield Th Mem) (st : GSt)
    (mem : Group.Mem Mem) : Except (Group.Stopped Th Mem) (GSt × Bool) :=
  match fuel with
  | 0 => .error (.fault st.tg none 0 .budget, st)
  | fuel + 1 =>
    match Group.move nx mem { st with log := #[] } [] with
    | .ok (.step st _) => runTgAux fuel nx st mem
    | .ok (.stop st b) => .ok (st, b)
    | .error e => .error e

/-- `Group.loop` under the default schedule (as `lake exe airlean-bin leaneval` runs it): the final state,
and whether every thread returned (`false`: parked on a spin-wait). -/
def runTg (nx : Th → Group.Yield Th Mem) (st : GSt)
    (mem : Group.Mem Mem := Concrete.bytes) :
    Except (Group.Stopped Th Mem) (GSt × Bool) :=
  runTgAux 100000000 nx st mem

/-- Run `mod.staticInits` (one thread each, deterministic, before the kernel starts — as Metal
initialises `[[function_constant]]` globals via `air.static_init`) on the setup memory `m`. -/
def runStaticInits (mod : Module) (L : Layout) (ftz : Bool) (prog : Eval.Prog)
    (approxRules : Array (Array ApproxRules.ARule)) (cap : Nat)
    (m : Mem) : Except String Mem := do
  if mod.staticInits.isEmpty then return m
  let ops := Concrete.ops L ftz
  let cd := Concrete.codec L ftz
  let nx := proveNext L ftz ops prog cd approxRules cap
  let one : Dim3 := ⟨1, 1, 1⟩
  let ctx : ThreadCtx :=
    { tg := ⟨0, 0, 0⟩, lid := ⟨0, 0, 0⟩, tsz := one, dispatchTsz := one, tgs := one, grid := one, tidx := 0 }
  let mut cur := m
  for name in mod.staticInits do
    let some fi := prog.find? name
      | throw s!"static initialiser {name} not defined"
    let th ← okR (Eval.start prog ctx fi #[])
    let st0 := Group.start nx (fun _ => mkThread th 0) 1 0 cur
    match runTg nx st0 Concrete.bytes with
    | .ok (st, true) =>
      if st.ths.any (·.state.unsure) then
        throw s!"static initialiser {name} used an open/approximate/uninitialised value"
      cur := st.mem
    | .ok (_, false) => throw s!"static initialiser {name} spin-waits"
    | .error (.fault _ _ _ f, _) => throw s!"static initialiser {name} faulted: {reprStr f}"
    | .error _ => throw s!"static initialiser {name} failed"
  pure cur

/-- Mark instructions covered by `ApproxRules` (fast-math `fcmp`/NaN violations, `fdiv`, FMA
contraction, `fmin`/`fmax`/`clamp` tie-breaking deviations, hardware `udiv` anomaly, etc.) as
approximate in `prog` so `Prove.Exec.step` and `ProveCheck` refuse to prove them exact rather than
silently assuming IEEE/LLVM semantics. Rules with an empty condition list (`ARule.when #[] _`) are
exact. For `udiv`/`urem`, the Apple GPU anomaly (docs/apple-gpu.md 4.10) affects non-loaded
32/64-bit dividends in `[2^32 - 128, 2^32)`: constant/foldable dividends in range get
`Eval.noteApprox`; non-foldable non-loaded dividends get `noteUdivCond` so `Prove.Exec.step`
emits a symbolic obligation excluding `[2^32 - 128, 2^32)`. -/
private def markProveApprox (prog : Eval.Prog) : Eval.Prog := Id.run do
  let mut fns : Array Eval.PFn := #[]
  for fnIdx in [0:prog.fns.size] do
    let f : Eval.PFn := prog.fns[fnIdx]!
    let (fr, folds) := ApproxRules.analyze f
    let mut code : Array PI := #[]
    for pc in [0:f.code.size] do
      let ins : PI := f.code[pc]!
      match fr.getD pc .none with
      | .none => code := code.push ins
      | .when cs _ =>
        if cs.isEmpty then code := code.push ins
        else
          let note' : UInt8 := match ins.op with
            | .ibin .udiv _ (.int w) a _ | .ibin .urem _ (.int w) a _ =>
              if w == 32 || w == 64 then
                match a with
                | .const (.int _ v) =>
                  if ApproxRules.udivWrongFrom ≤ v && v < ApproxRules.two32 then
                    ins.note ||| Eval.noteApprox
                  else ins.note
                | _ =>
                  if folds a then ins.note ||| Eval.noteApprox
                  else ins.note ||| noteUdivCond
              else ins.note
            | _ => ins.note ||| Eval.noteApprox
          code := code.push { ins with note := note' }
      | .always =>
        code := code.push { ins with note := ins.note ||| Eval.noteApprox }
    fns := fns.push { f with code }
  return { prog with fns }

/-- True when `prog` contains a `udiv`/`urem` flagged by `ApproxRules` as subject to Apple GPU's
hardware constant-dividend anomaly. -/
def hasApproxUdiv (prog : Eval.Prog) : Bool :=
  prog.fns.any fun f =>
    f.code.any fun ins =>
      ins.note &&& Eval.noteApprox != 0 &&
        match ins.op with
        | .ibin .udiv .. | .ibin .urem .. => true
        | _ => false

def mkCtx (sp : Spec) (mod : Module) (cap : Nat)
    (fcs : Std.HashMap Nat ByteArray := {}) (maxUnroll : Nat := 32) : Except String Ctx := do
  let ftz := mod.compileOptions.contains "air.compile.denorms_disable"
  let L := Layout.ofModule mod
  let ops := Concrete.ops L ftz
  let some kfn := mod.function? sp.kernel | throw s!"kernel {sp.kernel} not defined"
  let some ki := mod.kernels.find? (·.name == sp.kernel) | throw s!"kernel {sp.kernel} not in !air.kernel"
  let s ← setupGlobals mod L ops fcs
  let E ← baseEnv sp ftz
  let (s, args) ← setupArgs sp E mod L kfn ki s
  let gv (n : String) : Option Val :=
    s.globals.get? n <|> (if (mod.function? n).isSome then some (.ptr 0 Ptr.null) else none)
  let prog0 := Eval.prepare ops mod gv
  let (prog1, approxRules) := ApproxRules.withRules prog0 false
  let prog := markProveApprox prog1
  let memInit ← runStaticInits mod L ftz prog approxRules cap s.mem
  let s := { s with mem := memInit }
  let some kfi := prog.find? sp.kernel | throw "kernel not compiled"
  let G := sp.grid
  let T := sp.tg
  if G.x == 0 || G.y == 0 || G.z == 0 then throw "grid dimension 0"
  if T.x == 0 || T.y == 0 || T.z == 0 then throw "threadgroup dimension 0"
  let tpg : Dim3 := ⟨(G.x + T.x - 1) / T.x, (G.y + T.y - 1) / T.y, (G.z + T.z - 1) / T.z⟩
  let mut groups := #[]
  for z in [0:tpg.z] do
    for y in [0:tpg.y] do
      for x in [0:tpg.x] do
        let c : Dim3 := ⟨x, y, z⟩
        let tsz : Dim3 := ⟨min T.x (G.x - x * T.x), min T.y (G.y - y * T.y), min T.z (G.z - z * T.z)⟩
        groups := groups.push (c, tsz)
  pure { spec := sp, mod, L, ftz, prog, kfi, setup := s, args, cap, groups, tpg, env := E, maxUnroll, approxRules }

def Ctx.threadCtx (c : Ctx) (g : Dim3 × Dim3) (t : Nat) : ThreadCtx :=
  let (tg, tsz) := g
  let lid : Dim3 := ⟨t % tsz.x, t / tsz.x % tsz.y, t / (tsz.x * tsz.y)⟩
  { tg, lid, tsz, dispatchTsz := c.spec.tg, tgs := c.tpg, grid := c.spec.grid, tidx := t }

def Ctx.argVals (c : Ctx) (ctx : ThreadCtx) : Except String (Array Val) :=
  c.args.mapM fun
    | .val v => pure v
    | .builtin nm ty => okR (ctx.builtin nm ty)

/-! ## Symbolic launch -/

def Ctx.code (c : Ctx) : Code :=
  { fns := c.prog.fns, maxDepth := c.prog.maxDepth, sharedAlloc := c.prog.sharedAlloc,
    L := c.L, ftz := c.ftz }

/-- Does the kernel (or any defined helper function) wait at barriers or SIMD collectives? -/
def Ctx.hasBarrier (c : Ctx) : Bool :=
  c.prog.fns.any fun fn => fn.code.any fun i =>
    i.op matches .sync (.barrier _) .. || i.op matches .sync (.simd ..) ..

/-- Sizes of the allocations by (address space, id). -/
def Ctx.sizes (c : Ctx) : Std.HashMap (Nat × Nat) Nat := Id.run do
  let mut m : Std.HashMap (Nat × Nat) Nat := {}
  for i in [0:c.setup.mem.allocs.size] do
    let a := c.setup.mem.allocs[i]!
    m := m.insert (a.as, firstId + i) a.data.size
  m

def Ctx.isTg (c : Ctx) (l : Loc) : Bool := c.setup.tgAllocs.contains l.alloc

/-- Is the allocation's content fixed (a global, a buffer given by value)? -/
def Ctx.fixedByte (c : Ctx) (l : Loc) : Option Nat := do
  if c.isTg l then none
  let a ← c.setup.mem.get? l.alloc
  match a.kind with
  | .buffer _ =>
    let (b, _, _) ← c.setup.bufAt.find? (·.2.2 == l.alloc)
    if b.fixed.isSome then a.data[l.off]?.map (·.toNat) else none
  | _ => a.data[l.off]?.map (·.toNat)

/-- The byte at `l` before the launch: fixed, or an input node. -/
def Ctx.initByte (c : Ctx) (l : Loc) : DM Arg := do
  if c.isTg l then throw "read of threadgroup memory before it is written"
  match c.fixedByte l with
  | some v => pure (.imm v)
  | none => dm (·.inputByte l)

def Ctx.allocOf (c : Ctx) (name : String) : Option (Nat × Nat) :=
  match c.setup.bufAt.find? (·.1.name == name) with
  | some (_, as, al) => some (as, al)
  | none =>
    match c.setup.aliasAt.find? (·.1.name == name) with
    | some (_, as, al, 0) => some (as, al)
    | _ => none

/-- The concrete start of thread `t` of threadgroup `g` (`Eval.start`). -/
def Ctx.startThread (c : Ctx) (g : Dim3 × Dim3) (t : Nat) : Except String Thread := do
  let vs ← c.argVals (c.threadCtx g t)
  match Eval.start c.prog (c.threadCtx g t) c.kfi vs with
  | .ok th => pure th
  | .error f => throw s!"thread start: {reprStr f}"

/-- A symbolic thread at the start of a concrete one: its registers as constants, and private
allocation base matching `mkThread`. -/
def symStart (th : Thread) (privBase : Nat) : Except String STh := do
  let regs ← th.regs.toList.mapM fun v => match SV.ofVal v with
    | some s => pure s
    | none => throw "a kernel argument of an unsupported kind"
  pure { fn := th.fn, pc := 0, regs := regs.toArray, steps := 0,
         priv := { base := privBase }, lane := th.ctx.tidx % Group.SIMD }

/-- The number of threads of threadgroup `g`. -/
def groupSize (g : Dim3 × Dim3) : Nat := g.2.x * g.2.y * g.2.z

/-- The symbolic threads of the launch, threadgroup after threadgroup. -/
def Ctx.symThreads (c : Ctx) : Except String (Array STh) := do
  let ths ← c.groups.toList.flatMap (fun g => (List.range (groupSize g)).map (g, ·)) |>.mapM
    fun (g, t) => do symStart (← c.startThread g t) (2 ^ 23 + Concrete.privMax * t)
  pure ths.toArray

/-- The symbolic threads of threadgroup `g`. -/
def Ctx.groupThreads (c : Ctx) (g : Nat) : Except String (Array STh) := do
  let ths ← (List.range (groupSize c.groups[g]!)).mapM fun t => do
    symStart (← c.startThread c.groups[g]! t) (2 ^ 23 + Concrete.privMax * t)
  pure ths.toArray

/-- `m` without the bytes of threadgroup memory (`tg`). -/
def dropTg (tg : Loc → Bool) (m : Std.HashMap Loc Arg) : Std.HashMap Loc Arg :=
  m.filter fun l _ => !tg l

/-- Threadgroups `g ..< g + n` one after another, each a run of its own on the device bytes the
earlier ones left (its threadgroup memory starts unwritten); `fps` gets each one's footprints. -/
def Ctx.groupsFrom (c : Ctx) (L : Launch) : Nat → Nat → GRes → Array Fp → DM (GRes × Array Fp)
  | 0, _, r, fps => pure (r, fps)
  | n + 1, g, r, fps => do
    let ths ← match c.groupThreads g with
      | .ok ths => pure ths
      | .error e => throw e
    let r' ← runFrom c.code L c.initByte L.maxIntervals 0 ths (dropTg c.isTg r.mem) r.obls {} false
    c.groupsFrom L n (g + 1)
      { r' with intervals := r.intervals + r'.intervals, stuck := r.stuck || r'.stuck,
                usedColl := r.usedColl || r'.usedColl } (fps.push r'.fp)

/-- Project a threadgroup's footprint `fp` to its device-memory (`!c.isTg`) writes, reads, and
regions as a `TSum` so inter-threadgroup race checking shares `raceCheck` directly (`V37`). -/
def Fp.toDevTSum (c : Ctx) (fp : Fp) : TSum :=
  { endAt := .done
    th := default
    writes := #[]
    reads := fp.reads.filter fun l => !c.isTg l
    wset := fp.writes.filter fun l => !c.isTg l
    wcond := fp.wcond
    rcond := fp.rcond
    regions := fp.regions.filter fun (_, al) => !c.setup.tgAllocs.contains al
    obls := #[] }

/-- Symbolic inter-threadgroup race check on device memory (`!c.isTg l`): unconditional write-write
and write-read conflicts fail immediately; conditional (symbolic-scatter / symbolic-gather)
conflicts become symbolic non-overlap obligations (`V37`). -/
def Ctx.crossRaceCheck (c : Ctx) (fps : Array Fp) : DM (Array (Arg × String)) := fun d =>
  match (raceCheck (fps.map (·.toDevTSum c))).run d with
  | .ok r => .ok r
  | .error msg =>
    let msg' :=
      if msg.startsWith "possible race " then
        match msg.splitOn " (threads " with
        | [pfx, rest] =>
          let pair := if rest.endsWith ")" then (rest.dropEnd 1).toString else rest
          let tail := (pfx.drop "possible race ".length).toString
          s!"possible race between threadgroups {pair} {tail}"
        | _ => msg
      else msg
    .error msg'

/-- Threadgroups `g ..< g + n` one after another, enforcing barrier `mem_flags` inside each
threadgroup (`runFromFlags`). -/
def Ctx.groupsFromFlags (c : Ctx) (L : Launch) : Nat → Nat → GRes → Array Fp → DM (GRes × Array Fp)
  | 0, _, r, fps => pure (r, fps)
  | n + 1, g, r, fps => do
    let ths ← match c.groupThreads g with
      | .ok ths => pure ths
      | .error e => throw e
    let r' ← runFromFlags c.code L c.initByte L.maxIntervals 0 ths (dropTg c.isTg r.mem) r.obls {} false #[]
    c.groupsFromFlags L n (g + 1)
      { r' with intervals := r.intervals + r'.intervals, stuck := r.stuck || r'.stuck,
                usedColl := r.usedColl || r'.usedColl } (fps.push r'.fp)

/-- Whether threadgroup footprint `fp` has any dynamic-offset read region in device memory. -/
def Fp.hasDevRegions (c : Ctx) (fp : Fp) : Bool :=
  fp.regions.any fun (_, al) => !c.setup.tgAllocs.contains al

/-- Project one threadgroup `g`'s concrete device-memory byte accesses into `SweepDisjoint.SpanItem`s. -/
def fpDevSpans (c : Ctx) (g : Nat) (fp : Fp) : List SweepDisjoint.SpanItem :=
  let ws := (fp.writes.toList.filter fun l => !c.isTg l).map fun l =>
    ({ alloc := l.alloc, lo := l.off, hi := l.off + 1, owner := g, isWrite := true } : SweepDisjoint.SpanItem)
  let rs := (fp.reads.toList.filter fun l => !c.isTg l).map fun l =>
    ({ alloc := l.alloc, lo := l.off, hi := l.off + 1, owner := g, isWrite := false } : SweepDisjoint.SpanItem)
  ws ++ rs

/-- Collect all per-threadgroup concrete device-memory byte spans across `fps`. -/
def crossRaceSpans (c : Ctx) (fps : Array Fp) : List SweepDisjoint.SpanItem :=
  (List.range fps.size).flatMap fun g => fpDevSpans c g fps[g]!

/-- Inter-threadgroup race check with O(N log N) `SweepDisjoint.allDisjointSweep` fast-path:
when no threadgroup has dynamic device read regions and all concrete device byte spans are
pairwise disjoint across distinct threadgroups (`allDisjointSweep = true`, backed by
`SweepDisjoint.allDisjointSweep_sound`), short-circuit in O(N log N); otherwise fall back to
full symbolic `c.crossRaceCheck fps`. -/
def Ctx.crossRaceCheckSweep (c : Ctx) (fps : Array Fp) : DM (Array (Arg × String)) :=
  if fps.all (fun fp => !fp.hasDevRegions c) &&
     SweepDisjoint.allDisjointSweep (crossRaceSpans c fps) then
    pure #[]
  else
    c.crossRaceCheck fps

/-- Evaluate the launch symbolically. Without barriers and threadgroup memory the threads of all
threadgroups run as one group (they share only device memory, and the race check covers all of
them); otherwise the threadgroups run one after another, and must not touch a device byte
another one writes (`crossRaceCheckSweep`). -/
def symLaunch (c : Ctx) : DM GRes := do
  if c.cap = 0 then throw "no step budget"
  unless c.sizes.toList.all (·.2 ≤ 2 ^ 63) do throw "an allocation of 2^63 bytes or more"
  let L : Launch := { sizes := c.sizes, cap := c.cap, maxVisits := c.maxUnroll }
  if c.groups.size > 1 && (c.hasBarrier || !c.setup.tgAllocs.isEmpty) then
    let (res, fps) ← c.groupsFromFlags L c.groups.size 0 { mem := {}, obls := #[], intervals := 0 } #[]
    let robs ← c.crossRaceCheckSweep fps
    pure { res with obls := res.obls ++ robs }
  else
    let init ← match c.symThreads with
      | .ok ths => pure ths
      | .error e => throw e
    let res ← runGroupFlags c.code L c.initByte init
    -- threadgroups run one after another: one interval (no barrier or collective) splits into them
    if c.groups.size != 1 && (res.intervals != 1 || res.usedColl) then
      throw "threadgroups that wait at barriers or collectives"
    pure res

/-! ## Concrete launch -/

/-- Fresh threadgroup memory: zero bytes, uninitialised. -/
def freshTg (s : Setup) (m : Mem) : R Mem :=
  s.tgAllocs.foldlM (fun m id =>
    Concrete.setBytes m (id - firstId) (fun d => zeros d.size) (fun st => zeros st.size) (some true)) m

def faultText : Fault → String
  | .oob _ off n size w =>
    s!"{if w then "write" else "read"} of {n} bytes at offset {off} of a {size}-byte allocation"
  | .nullDeref w => s!"{if w then "write" else "read"} through null"
  | .dead _ w => s!"{if w then "write" else "read"} of a dead allocation"
  | .constWrite _ off n => s!"write of {n} bytes to read-only constant memory at offset {off}"
  | .divByZero => "division by zero"
  | .divOverflow => "division overflow"
  | .unreachable => "unreachable"
  | .uninit _ off n => s!"uninitialised read of {n} bytes at offset {off}"
  | .poisonUse w => s!"poison or undef used as {w}"
  | .unsupported w => w
  | .budget => "step budget"

/-- How a concrete run ended. -/
inductive CEnd where
  /-- `undef`: a thread used a value the semantics leaves open (`Th.unsure`). -/
  | ok (m : Mem) (undef : Bool)
  | fault (why : String)
  /-- Not a run the semantics decides (budget, unsupported operation). -/
  | other (why : String)

/-- Run the launch on memory `m0` (the setup's memory with the inputs written). -/
def concreteRun (c : Ctx) (m0 : Mem) : CEnd := Id.run do
  let ops := Concrete.ops c.L c.ftz
  let cd := Concrete.codec c.L c.ftz
  let nx := proveNext c.L c.ftz ops c.prog cd c.approxRules c.cap
  let mut m := m0
  let mut undef := false
  for g in c.groups do
    let (cc, tsz) := g
    let n := tsz.x * tsz.y * tsz.z
    let mut init : Array Th := #[]
    for t in [0:n] do
      let ctx := c.threadCtx g t
      let .ok vs := c.argVals ctx | return .other "builtin"
      let .ok th := Eval.start c.prog ctx c.kfi vs | return .other "thread start"
      init := init.push (mkThread th t)
    let lin := cc.x + c.tpg.x * (cc.y + c.tpg.y * cc.z)
    let .ok mt := freshTg c.setup m | return .other "threadgroup memory"
    match runTg nx (Group.start nx (fun j => init[j]!) n lin mt) kernelBytes with
    | .ok (_, false) => return .other "spin-wait on another threadgroup"
    | .ok (st, true) =>
      m := st.mem
      undef := undef || st.ths.any (·.state.unsure)
    | .error (.fault _ _ _ f, st) =>
      match f with
      | .budget => return .other "step budget"
      | .unsupported w => return .other w
      | f =>
        -- a fault after a value the semantics leaves open may not happen on the GPU
        if undef || st.ths.any (·.state.unsure) then return .other "a fault after an open value"
        return .fault (faultText f)
    | .error _ => return .other "scheduler"
  return .ok m undef

/-- The setup's memory with buffer contents `data` (by allocation id) written. -/
def withInputs (c : Ctx) (data : Std.HashMap Nat ByteArray) : Except String Mem := do
  let mut m := c.setup.mem
  for (id, d) in data.toList do
    m ← okR (Concrete.setBytes m (id - firstId) (fun _ => d)
      (fun _ => ⟨Array.replicate d.size stInit⟩))
  pure m

def memByte (m : Mem) (l : Loc) : Nat :=
  ((m.get? l.alloc).bind fun a => a.data[l.off]?).map (·.toNat) |>.getD 0

/-! ## Values of the nodes for concrete memory -/

/-- Every node's value when the input bytes are those of `m0` and each opaque node has the value
of its operation. -/
def Dag.evalC (d : Dag) (m0 : Mem) : Array PBV := Id.run do
  let mut vals : Array PBV := Array.mkEmpty d.nodes.size
  for k in [0:d.nodes.size] do
    let n := d.nodes[k]!
    let get := getA vals
    let v : PBV := match n.op with
      | .var =>
        match d.inputs.get? k, d.opq.get? k with
        | some l, _ => ⟨BitVec.ofNat n.w (memByte m0 l)⟩
        | none, some o =>
          let x := (n.a.val get (o.argWidth 0)).toNat
          let y := (n.b.val get (o.argWidth 1)).toNat
          let z := (n.c.val get (o.argWidth 2)).toNat
          ⟨BitVec.ofNat n.w (o.eval (UInt64.ofNat x) (UInt64.ofNat y) (UInt64.ofNat z)).toNat⟩
        | none, none => ⟨BitVec.ofNat n.w 0⟩
      | _ => ⟨n.sem k (fun _ => 0) get⟩
    vals := vals.push v
  vals

def argNat (vals : Array PBV) (w : Nat) (a : Arg) : Nat := (a.val (getA vals) w).toNat

/-! ## The spec on concrete memory -/

/-- The spec's environment reading bytes of `m0` (before) and `m1` (after). -/
def Ctx.concreteEnv (c : Ctx) (m0 m1 : Mem) : Env :=
  { c.env with
    allocOf := c.allocOf
    byte := fun fin l => pure (.imm (memByte (if fin then m1 else m0) l)) }

/-- Does each condition hold (`none`: it does not evaluate to a constant)? -/
def Ctx.condsC (c : Ctx) (m0 m1 : Mem) (cs : Array Cond) (final : Bool) :
    Except String (Array (Option Bool)) := do
  let E := { c.concreteEnv m0 m1 with final }
  cs.mapM fun cd => do
    match (elabCond E cd).run default with
    | .ok (.imm v, _) => pure (some (v % 2 == 1))
    | .ok _ => pure none
    | .error e => throw e

end AIRLean.Prove
