import AIRLean.Symb.Intr

/-!
# Instruction semantics of the stage C executor (the port of `tests/symb_ref/ops.py`, formerly airlean/symb/)

`execute` runs one path from its state until it ends (a `ret` of the kernel, `unreachable`, a
switch without a feasible case) or is abandoned (`Exc.abort`); a branch both of whose sides are
feasible forks: the false side is pushed on the path stack (`Eng.stack`). A branch on unknown
data first tries to merge its two sides at the branch's immediate post-dominator (`tryMerge`).
`run` is `Engine.run`: depth-first over the path stack within the budgets.
-/

namespace AIRLean.Symb.Search
open AIRLean.IR AIRLean.Sem AIRLean.Sem.Eval

def MERGE_MAX_STATES : Nat := 16
def MERGE_MAX_BLOCKS : Nat := 64

private def tyStrAux (fuel : Nat) (t : Ty) : String :=
  match fuel with
  | 0 => "..."
  | fuel + 1 =>
    match t with
    | .int w => s!"i{w}"
    | .float k => match k with
      | .half => "half" | .bfloat => "bfloat" | .float => "float" | .double => "double"
    | .void => "void"
    | .label => "label"
    | .metadata => "metadata"
    | .ptr t as => s!"{tyStrAux fuel t}{if as != 0 then s!" addrspace({as})" else ""}*"
    | .vec n e => s!"<{n} x {tyStrAux fuel e}>"
    | .arr n e => s!"[{n} x {tyStrAux fuel e}]"
    | .struct fs p =>
      let inner := ", ".intercalate (fs.map (tyStrAux fuel))
      if p then s!"<\{ {inner} }>" else s!"\{ {inner} }"
    | .named n => s!"%{n}"
    | .func r ps _ => s!"{tyStrAux fuel r} ({", ".intercalate (ps.map (tyStrAux fuel))})"

def tyStr (t : Ty) : String := tyStrAux 10000 t

def binName : IR.BinOp → String
  | .add => "add" | .sub => "sub" | .mul => "mul" | .sdiv => "sdiv" | .udiv => "udiv"
  | .srem => "srem" | .urem => "urem" | .shl => "shl" | .lshr => "lshr" | .ashr => "ashr"
  | .and => "and" | .or => "or" | .xor => "xor" | .fadd => "fadd" | .fsub => "fsub"
  | .fmul => "fmul" | .fdiv => "fdiv" | .frem => "frem"

/-! ## Operands -/

/-- A constant operand (`Engine.const`): the interpreter's value of it. -/
def constOf (v : Value) : EM SV := do
  let c ← read
  match v with
  | .md _ => return .none
  | .global n _ =>
    if c.inp.mod.globals.any (·.name == n) then pure () else
    if (c.inp.mod.function? n).isSome then return .pu s!"function pointer @{n}"
  | _ => pure ()
  match Eval.constVal c.inp.ops c.inp.mod c.inp.gv 64 v with
  | .ok x => fromValM c.inp.L c.nAllocs x
  | .error _ => abort s!"constant {repr v |>.pretty 60}"

def evIn (fr : Frame) (v : Value) : EM (SV × Poi) := do
  match v with
  | .local n _ => match fr.regs.get? n with
    | some x => return x
    | none => abort s!"undefined local %{n}"
  | v => return (← constOf v, #[])

def ev (v : Value) : EM (SV × Poi) := do
  match v with
  | .local n _ => match (← getSt).frames.back!.regs.get? n with
    | some x => return x
    | none => abort s!"undefined local %{n}"
  | v => return (← constOf v, #[])

def pushState (s : St) : EM Unit := do
  if (← get).noFork then throw .noMerge
  modify fun e => { e with stack := e.stack.push s }

/-- Run `act` on state `s` instead of the current one: `s` as it ends, the current state kept. -/
def onSt {α : Type} (s : St) (act : EM α) : EM (α × St) := do
  let cur ← modifyGet fun e => (e.st, { e with st := s })
  let a ← try act catch ex => do
    modify fun e => { e with st := cur }
    throw ex
  let s' ← modifyGet fun e => (e.st, { e with st := cur })
  return (a, s')

/-! ## Control flow -/

def goto (label : String) : EM Unit := do
  let c ← read
  let fr ← topFrame
  let fi := c.fis[fr.fi]!
  let some b := fi.labels.get? label | abort s!"unknown label %{label}"
  let src := fi.fn.blocks[fr.blk]!.label
  let blk := fi.fn.blocks[b]!
  if let some body := fi.body.get? b then
    if !body.contains fr.blk && !fr.iters.isEmpty then
      modFrame fun f => { f with iters := f.iters.filter fun k _ => k.1 != b }
  let k := fi.nphi[b]!
  if k > 0 then
    let L ← ctxL
    let isFloatLike (t : Ty) : Bool := match L.resolve t with
      | .float _ => true
      | .vec _ e => match L.resolve e with | .float _ => true | _ => false
      | _ => false
    let mut vals := #[]
    for phi in blk.instrs.extract 0 k do
      let .phi inc := phi.op | continue
      match inc.find? (·.2 == src) with
      | some (v, _) =>
        let evv ← match v with
          | .undef t => if isFloatLike t then pure (← fresh t true "undef", #[]) else evIn fr v
          | _ => evIn fr v
        vals := vals.push (phi.res.getD "", evv)
      | none => abort s!"phi at line {phi.line} has no incoming value for %{src}"
    modFrame fun f => { f with regs := vals.foldl (fun r (n, v) => r.insert n v) f.regs }
  modFrame fun f => { f with blk := b, ip := k }
  modify fun e => { e with coveredBlocks := e.coveredBlocks.insert (fr.fi, b) }

private def sel1Aux (fuel : Nat) (c : SV) (x y : SV) (t : Ty) : EM (Option SV) := do
  match fuel with
  | 0 => return none
  | fuel + 1 =>
    let .s cs := c | return some (if c.iv % 2 == 1 then x else y)
    let L ← ctxL
    match L.resolve t with
    | .int w => return some (← tm (ite c x y w))
    | .float _ =>
      match x, y with
      | .f k a, .f k' b => if k == k' && a == b then return some x
      | _, _ => pure ()
      return some (.fs (cs.dd || ddOf #[x, y] || true))
    | .ptr .. =>
      match x, y with
      | .p u o, .p u' o' => if u == u' then return some (.p u (← tm (ite c o o' 64))) else return none
      | _, _ => return none
    | rt =>
      match rt, x, y with
      | .vec _ e, .t xs, .t ys =>
        let mut out := #[]
        for (a, b) in xs.zip ys do
          match ← sel1Aux fuel c a b e with
          | some v => out := out.push v
          | none => return none
        return some (.t out)
      | _, _, _ => return none

/-- `_sel1`: select on one scalar; none for pointers into different allocations. -/
def sel1 (c : SV) (x y : SV) (t : Ty) : EM (Option SV) := sel1Aux 1024 c x y t

/-! ## Path merging (`ops.try_merge`) -/

def PURE_CALL_PREFIXES : List String :=
  ["llvm.memset", "llvm.memcpy", "llvm.memmove", "llvm.lifetime", "llvm.assume", "air.atomic", "airlean.",
   "air.wg.barrier", "air.simdgroup_matrix", "air.store", "air.load"]

def isPureOp : IR.Op → Bool
  | .alloca .. | .atomicrmw .. | .cmpxchg .. | .fence _ | .phi _ => false
  | .br _ | .condbr .. | .switch .. | .ret _ | .unreachable => false
  | _ => true

def guardOf (pc : Array Tm) (baseLen : Nat) : EM Tm := do
  let g := pc.extract baseLen pc.size
  if g.size > 1 then tm (andT g.toList) else return g.getD 0 Tm.tt

def mergeMem (mems : Array AMem) (guards : Array Tm) (guardDds : Array Bool) : EM AMem := do
  let m0 := mems[0]!
  if mems.size == 1 then return m0
  if !mems.all (·.live == m0.live) then throw .noMerge
  let L ← ctxL
  let mut out := { m0 with cells := {} }
  let mut offs : Array Int := #[]
  let mut seen : Std.HashSet Int := {}
  for m in mems do
    for (o, _) in m.cells.toList do
      if !seen.contains o then seen := seen.insert o; offs := offs.push o
  for o in offs do
    let cs := mems.map (·.cells.get? o)
    let c0 := cs[0]!
    let same := cs.all fun c => match c, c0 with
      | some a, some b => a.stamp == b.stamp
      | _, _ => false
    if same then
      if let some c := c0 then out := { out with cells := out.cells.insert o c }
      continue
    let anyPoi := cs.any fun | some c => !c.p.isEmpty | none => false
    let some c0 := c0 | do if anyPoi then throw .noMerge else continue
    if cs.any (fun c => match c with
        | none => true
        | some c => c.n != c0.n || leafKind (L.resolve c.lt) != leafKind (L.resolve c0.lt)) then
      if anyPoi then throw .noMerge else continue
    let cl := cs.back!.get!
    let mut val? : Option SV := some cl.v
    let mut poi := cl.p
    let n := cs.size
    for i in [0:n - 1] do
      let k := n - 2 - i
      let c := cs[k]!.get!
      let g := guards[k]!
      let gdd := guardDds.getD k true
      let some val := val? | break
      match ← sel1 (.s ⟨g, 1, 0, 1, gdd⟩) c.v val c0.lt with
      | none => val? := none; break
      | some v => val? := some v
      poi ← pmerge (← pguard c.p g) (← pguard poi (← tm (notT g)))
    if let some v := val? then
      out := { out with cells := out.cells.insert o { n := c0.n, lt := c0.lt, v, p := poi, stamp := ← newStamp } }
    else if anyPoi then
      throw .noMerge
  if !mems.all (·.fills == m0.fills) then out := { out with fills := #[] }
  return out

/-! ## Instructions -/

def ptrOrAbort (pv : SV) (line : Nat) : EM Unit := do
  match pv with
  | .p .. => pure ()
  | .pu why => abort s!"memory access through unknown pointer at line {line} ({why})"
  | _ => abort s!"memory access through unknown pointer at line {line} (non-pointer)"

def intOp (op : IR.BinOp) (flags : List String) (line : Nat) (a b : SV) (pb : Poi) (w : Nat) :
    EM (SV × Poi) := do
  let isDiv := op == .udiv || op == .sdiv || op == .urem || op == .srem
  if isDiv then
    if !pb.isEmpty then poisonUse pb line "divisor"
    let signed := op == .sdiv || op == .srem
    -- none: False; some .t: True
    let mut cond : Option PC := none
    match b with
    | .s bx =>
      let eb := z b w
      if bx.lo == 0 then cond := some (.c (← tm (eqT eb (Tm.c 0 w))))
      if signed && bx.hi == mask w then
        let ov ← tm do andT [← eqT (z a w) (Tm.c (2 ^ (w - 1)) w), ← eqT eb (Tm.c (mask w) w)]
        match cond with
        | none => cond := some (.c ov)
        | some (.c x) => cond := some (.c (← tm (orT [x, ov])))
        | some .t => pure ()
    | _ =>
      if b.iv == 0 then cond := some .t
      else if signed && b.iv == mask w then
        let mn := 2 ^ (w - 1)
        match a with
        | .s ax => if ax.lo ≤ mn && mn ≤ ax.hi then cond := some (.c (← tm (eqT ax.e (Tm.c mn w))))
        | _ => if a.iv == mn then cond := some .t
    if let some cd := cond then
      check "div-by-zero" line cd (ddOf #[a, b])
        s!"{binName op} by zero{if signed then " or INT_MIN / -1" else ""}"
  let r ← tm (binop op a b w)
  let some oc ← tm (overflowCond op flags a b w) | return (r, #[])
  let fl := "/".intercalate (["nsw", "nuw", "exact"].filter flags.contains)
  let msg := if fl.isEmpty then s!"{binName op} by an amount >= {w}" else s!"{binName op} {fl} overflow"
  return (r, #[(line, oc, msg)])

def tiny (v : _root_.Float) : Bool := v != 0 && v.abs < 1.1754943508222875e-38

/-- `_approx_fbin`, with the interpreter's `Ops.approx` of the instruction (every contracted add)
and `Float.binop`'s own approximate results added. -/
def approxFbin (ins : Instr) (op : IR.BinOp) (f : Sem.Float.FBin) (k : FKind) (a b : SV) : EM Bool := do
  let c ← read
  if c.inp.ops.approx ins then return true
  if Sem.Float.rcpDivision f ins.flags k then return true
  let xs := match a with | .t es => es | x => #[x]
  let ys := match b with | .t es => es | x => #[x]
  if op == .fdiv && k == .half then
    for y in ys do
      if let .f _ yb := y then
        let d := (Sem.Float.toF64 .half yb).toBits
        let isZero := d &&& 0x7FFFFFFFFFFFFFFF == 0
        let isInf := d &&& 0x7FFFFFFFFFFFFFFF == 0x7FF0000000000000
        if !isZero && !isInf && d &&& 0xFFFFFFFFFFFFF != 0 then return true
  if c.inp.ftz && k == .float then
    for (x, y) in xs.zip ys do
      if let (.f _ xb, .f _ yb) := (x, y) then
        let xd := Sem.Float.toF64 .float xb
        let yd := Sem.Float.toF64 .float yb
        let h : _root_.Float := match op with
          | .fadd => xd + yd | .fsub => xd - yd | .fmul => xd * yd | _ => 0
        if tiny xd || tiny yd || tiny h then return true
  return false

def hBinop (ins : Instr) (op : IR.BinOp) (av bv : Value) : EM Unit := do
  let (a, pa) ← ev av
  let (b, pb) ← ev bv
  let L ← ctxL
  let t := L.resolve ins.ty
  let mut p ← if pa.isEmpty && pb.isEmpty then pure #[] else pmerge pa pb
  let res := ins.res.getD ""
  if let some f := Concrete.fbinOf op then
    let k := match elemTy L t with | .float k => k | _ => .float
    let ftz := (← read).inp.ftz
    let lane (x y : SV) : SV × Bool := match x, y with
      | .f _ xb, .f _ yb => let r := Sem.Float.binop f k ftz xb yb; (.f k r.bits, r.approx)
      | _, _ => (.fs true, false)
    match a, b with
    | .t xs, .t ys =>
      let rs := (xs.zip ys).map fun (x, y) => lane x y
      let anyF := rs.any (isFlt ·.1)
      if anyF && (rs.any (·.2) || (← approxFbin ins op f k a b)) then
        setReg res (.t (rs.map fun _ => .fs true), p)
      else setReg res (.t (rs.map (·.1)), p)
    | _, _ =>
      let (r, ap) := lane a b
      if isFlt r && (ap || (← approxFbin ins op f k a b)) then setReg res (.fs true, p)
      else setReg res (r, p)
    return
  match t with
  | .vec _ e =>
    let w := match L.resolve e with | .int w => w | _ => 0
    let xs := match a with | .t es => es | _ => #[]
    let ys := match b with | .t es => es | _ => #[]
    let mut out := #[]
    for (x, y) in xs.zip ys do
      let (r, q) ← intOp op ins.flags ins.line x y pb w
      out := out.push r
      if !q.isEmpty then p ← pmerge p q
    setReg res (.t out, p)
  | _ =>
    let w := match t with | .int w => w | _ => 0
    let (r, q) ← intOp op ins.flags ins.line a b pb w
    if !q.isEmpty then p ← pmerge p q
    setReg res (r, p)

def icmp1 (pred : ICmp) (x y : SV) (t : Ty) : EM SV := do
  match t with
  | .ptr .. =>
    match x, y with
    | .p u o, .p u' o' =>
      if u == u' then return ← tm (icmp pred o o' 64)
      if pred == .eq then return .i 0
      if pred == .ne then return .i 1
    | _, _ => pure ()
    freshInt 1 "pcmp" true
  | .int w => tm (icmp pred x y w)
  | _ => freshInt 1 "pcmp" true

def fcmp1 (pred : FCmp) (k : FKind) (x y : SV) : EM SV := do
  if pred == .true then return .i 1
  if pred == .false then return .i 0
  match x, y with
  | .f _ a, .f _ b => return .i (if Sem.Float.fcmp pred k (← read).inp.ftz a b then 1 else 0)
  | _, _ => freshInt 1 "fcmp" true

def insPath (agg : SV) (path : List Nat) (v : SV) : SV :=
  match path, agg with
  | [], _ => v
  | k :: rest, .t es => .t (es.set! k (insPath (es.getD k .none) rest v))
  | _ :: _, a => a

/-! ## Affine loop summarization helpers -/

private def flipICmp : ICmp → ICmp
  | .eq => .eq | .ne => .ne
  | .ult => .ugt | .ule => .uge | .ugt => .ult | .uge => .ule
  | .slt => .sgt | .sle => .sge | .sgt => .slt | .sge => .sle

private def negateICmp : ICmp → ICmp
  | .eq => .ne | .ne => .eq
  | .ult => .uge | .uge => .ult | .ule => .ugt | .ugt => .ule
  | .slt => .sge | .sge => .slt | .sle => .sgt | .sgt => .sle

private def safeLoopInstr (c : Ctx) (ins : Instr) : Bool :=
  if !isPureOp ins.op then false
  else match ins.op with
    | .call cal _ _ _ =>
      !(c.inp.mod.function? cal).any (!·.isDecl) && !PURE_CALL_PREFIXES.any (cal.startsWith ·)
    | _ => true

private def safeHeaderCmpInstr (ins : Instr) : Bool :=
  match ins.op with
  | .icmp .. | .bin .. | .cast .. | .select .. | .freeze .. => true
  | _ => false

/-- Trace a pointer value back through GEP/cast in `insns` to check whether it can target an alloca. -/
private def mayTargetAlloca (st : St) (fr : Frame) (insns : Array Instr) (ptr : Value) : Bool :=
  if st.mem.isEmpty then false else
  let rec go : Nat → Value → Bool
    | 0, _ => true
    | fuel + 1, v =>
      match v with
      | .local n _ =>
        match insns.find? (·.res == some n) with
        | some ins =>
          match ins.op with
          | .gep _ base _ | .cast .bitcast base _ | .cast .addrspacecast base _ => go fuel base
          | _ => true
        | none =>
          match fr.regs.get? n with
          | some (.p uid _, _) => st.mem.contains uid
          | _ => true
      | _ => false
  go 16 ptr

private def mustHold (c : Tm) : EM Bool := do
  let nc ← tm (notT c)
  return (← satModel nc).1 == .unsat

/-- Find a convergence block for multi-exit regions when `ipdom` is `none` (because some arm
returns early): returns the shallowest block reachable within `MERGE_MAX_BLOCKS` from at least
two arms without crossing a loop back-edge. -/
def findMergePoint (fi : FnInfo) (startBlk : Nat) (arms : Array (String × Tm)) : Option Nat := Id.run do
  let mut reachCnt : Std.HashMap Nat Nat := {}
  let mut minDist : Std.HashMap Nat Nat := {}
  for (lbl, _) in arms do
    let some b0 := fi.labels.get? lbl | continue
    let mut visited : Std.HashSet Nat := {}
    let mut q : Array (Nat × Nat) := #[(b0, 1)]
    let mut qi := 0
    while qi < q.size do
      let (b, d) := q[qi]!
      qi := qi + 1
      if visited.contains b || b == startBlk then continue
      visited := visited.insert b
      reachCnt := reachCnt.insert b (reachCnt.getD b 0 + 1)
      let prevD := minDist.getD b (MERGE_MAX_BLOCKS + 10)
      if d < prevD then minDist := minDist.insert b d
      if d < MERGE_MAX_BLOCKS then
        for s in fi.succ[b]! do
          if !visited.contains s && !(fi.body.get? s).any (·.contains b) then
            q := q.push (s, d + 1)
  let mut best : Option (Nat × Nat) := none
  for (b, cnt) in reachCnt.toList do
    if cnt ≥ 2 && fi.preds[b]!.size ≥ 2 then
      let d := minDist.getD b (MERGE_MAX_BLOCKS + 10)
      match best with
      | none => best := some (b, d)
      | some (_, bd) => if d < bd then best := some (b, d)
  return best.map (·.1)

private def unwrapCmpAux (cmpSearch : Array Instr) : Nat → Value → Bool → Option (ICmp × Value × Value × Bool)
  | 0, _, _ => none
  | fuel + 1, v, pol =>
    match v with
    | .local n _ =>
      match cmpSearch.find? (·.res == some n) with
      | some ins => match ins.op with
        | .icmp pred a b => some (pred, a, b, pol)
        | .bin .xor a (.int _ 1) => unwrapCmpAux cmpSearch fuel a (!pol)
        | .bin .xor (.int _ 1) a => unwrapCmpAux cmpSearch fuel a (!pol)
        | .bin .xor a (.int _ (-1)) => unwrapCmpAux cmpSearch fuel a (!pol)
        | .bin .xor (.int _ (-1)) a => unwrapCmpAux cmpSearch fuel a (!pol)
        | _ => none
      | none => none
    | _ => none

mutual

/-- Run the instructions of one merge sub-path's block (`try_merge`'s inner loop). -/
private def mergeBlockAux (fuel : Nat) (fi : FnInfo) : EM Unit := do
  match fuel with
  | 0 => throw .noMerge
  | fuel + 1 =>
    let st ← getSt
    let fr := st.frames.back!
    let blk := fi.fn.blocks[fr.blk]!
    let c ← read
    for ins in blk.instrs.extract fr.ip (blk.instrs.size - 1) do
      if !isPureOp ins.op then throw .noMerge
      if let .call cal _ _ _ := ins.op then
        if (c.inp.mod.function? cal).any (!·.isDecl) || PURE_CALL_PREFIXES.any (fun x => cal.startsWith x) then
          throw .noMerge
      if let .store _ p _ := ins.op then
        let (pv, _) ← ev p
        unless pv matches .p .. do throw .noMerge
      let _ ← stepAux fuel ins

private def tryMergeArmsAux (fuel : Nat) (arms : Array (String × Tm)) (armDd : Bool) : EM Bool := do
  match fuel with
  | 0 => return false
  | fuel + 1 =>
    if arms.size < 2 || arms.size > MERGE_MAX_STATES then return false
    let c ← read
    let st0 ← getSt
    let fr0 := st0.frames.back!
    let fi := c.fis[fr0.fi]!
    let P ← match ← ipdom fr0.fi fr0.blk with
      | some p => pure p
      | none =>
        match findMergePoint fi fr0.blk arms with
        | some p => pure p
        | none => return false
    let baseLen := st0.pc.size
    let subDd := st0.pcDd || armDd
    let mut work : Array (St × String × Nat) := #[]
    for (label, guard) in arms do
      let (_, s2) ← onSt st0 (assume guard none)
      work := work.push ({ s2 with pcDd := subDd }, label, 0)
    let saved := (← get).noFork
    modify fun e => { e with noFork := true }
    let r ← try
        let mut done : Array (St × Nat) := #[]
        let mut exits : Array St := #[]
        while !work.isEmpty do
          let (s2, label, nb) := work.back!
          work := work.pop
          let f2blk := s2.frames.back!.blk
          let some lb := fi.labels.get? label | throw .noMerge
          if lb == P then
            done := done.push (s2, f2blk)
            continue
          if nb > MERGE_MAX_BLOCKS || (fi.body.get? lb).any (·.contains f2blk) then throw .noMerge
          let (stepRes, _) ← onSt s2 do
            goto label
            mergeBlockAux fuel fi
            let s ← getSt
            let blk := fi.fn.blocks[s.frames.back!.blk]!
            let term := blk.instrs.back!
            match term.op with
            | .br tgt => return Sum.inl #[(← getSt, tgt, nb + 1)]
            | .condbr cv tt ff =>
              let (v, cp) ← ev cv
              if !cp.isEmpty then poisonUse cp term.line "branch condition"
              match v with
              | .s vx =>
                let (okT, okF, mt, mf) ← split vx.e
                if okT && okF then
                  let s ← getSt
                  let (_, s3) ← onSt s do
                    assume (← tm (notT vx.e)) mf
                    if vx.dd then modSt fun st => { st with pcDd := true }
                  assume vx.e mt
                  if vx.dd then modSt fun st => { st with pcDd := true }
                  return Sum.inl #[(s3, ff, nb + 1), (← getSt, tt, nb + 1)]
                return Sum.inl #[(← getSt, if okT then tt else ff, nb + 1)]
              | _ => return Sum.inl #[(← getSt, if v.iv % 2 == 1 then tt else ff, nb + 1)]
            | .ret _ | .unreachable =>
              -- Advance ip to the terminator so deferred execution runs only the exit instruction.
              modFrame fun fr => { fr with ip := blk.instrs.size - 1 }
              return Sum.inr (← getSt)
            | _ => throw .noMerge
          match stepRes with
          | .inl more =>
            work := work ++ more
            if more.size == 2 && work.size + done.size + exits.size > MERGE_MAX_STATES then
              throw .noMerge
          | .inr exSt =>
            exits := exits.push exSt
            if work.size + done.size + exits.size > MERGE_MAX_STATES then throw .noMerge
        if done.isEmpty then throw .noMerge
        let Pb := fi.fn.blocks[P]!
        let nphi := fi.nphi[P]!
        let mut out : Array (String × (SV × Poi)) := #[]
        for phi in Pb.instrs.extract 0 nphi do
          let .phi inc := phi.op | continue
          let mut acc : Option (SV × Poi) := none
          for i in [0:done.size] do
            let (s2, src) := done[done.size - 1 - i]!
            let srcL := fi.fn.blocks[src]!.label
            let some (v, _) := inc.reverse.find? (·.2 == srcL) | throw .noMerge
            let (val, poi) ← evIn s2.frames.back! v
            let ge ← guardOf s2.pc baseLen
            match acc with
            | none => acc := some (val, poi)
            | some (av, ap) =>
              let some mv ← sel1 (.s ⟨ge, 1, 0, 1, s2.pcDd⟩) val av phi.ty | throw .noMerge
              acc := some (mv, ← pmerge (← pguard poi ge) (← pguard ap (← tm (notT ge))))
          out := out.push (phi.res.getD "", acc.getD (.none, #[]))
        if done.any (·.1.nextUid != st0.nextUid) then throw .noMerge
        let mut guards := #[]
        for (s2, _) in done do guards := guards.push (← guardOf s2.pc baseLen)
        let guardDds := done.map (·.1.pcDd)
        let mut newmem : Std.HashMap Nat AMem := {}
        for (uid, _) in st0.mem.toList do
          newmem := newmem.insert uid (← mergeMem (done.map fun (s2, _) => s2.mem.getD uid default) guards guardDds)
        pure (some (out, newmem, guards, guardDds.any id, exits))
      catch ex => do
        modify fun e => { e with noFork := saved, st := st0 }
        match ex with
        | .noMerge => pure none
        | ex => throw ex
    modify fun e => { e with noFork := saved }
    match r with
    | none =>
      setSt st0
      stat "merge-refused"
      return false
    | some (out, newmem, guards, anyDoneDd, exits) =>
      setSt st0
      modFrame fun fr => { fr with regs := out.foldl (fun r (n, v) => r.insert n v) fr.regs,
                                   blk := P, ip := fi.nphi[P]! }
      modSt fun s => { s with mem := newmem, pcDd := if armDd || anyDoneDd then true else st0.pcDd }
      if !exits.isEmpty then
        -- Constrain the merged path to the disjunction of the guards that actually reached `P`.
        let doneGuard ← tm (orT guards.toList)
        assume doneGuard none
        for ex in exits do
          let efr := ex.frames.back!
          let eblk := c.fis[efr.fi]!.fn.blocks[efr.blk]!
          let isTopRet := ex.frames.size == 1 &&
            match eblk.instrs[efr.ip]? with
            | some ins => match ins.op with | .ret _ => true | _ => false
            | none => false
          if isTopRet then
            stat "paths-completed"
          else
            stat "forks"
            pushState ex
        stat "merged-partial"
      stat "merged-regions"
      if !armDd then stat "merged-non-dd"
      return true

private def trySummarizeAffineLoopAux (fuel : Nat) (h : Nat) (cv : Value) (t f : String) (ce : Tm)
    (okT okF : Bool) (mt mf : Option Model) (cxDd : Bool) : EM Bool := do
  match fuel with
  | 0 => return false
  | fuel + 1 =>
    let c ← read
    if c.unroll < 64 then return false
    let st0 ← getSt
    let fr0 := st0.frames.back!
    if fr0.blk != h then return false
    let fi := c.fis[fr0.fi]!
    let some body := fi.body.get? h | return false
    let inBody (l : String) : Bool := (fi.labels.get? l).any body.contains
    let stayOnTrue := inBody t
    if stayOnTrue == inBody f then return false
    let stayLabel := if stayOnTrue then t else f
    let exLabel := if stayOnTrue then f else t
    let stayFeasible := if stayOnTrue then okT else okF
    let exFeasible := if stayOnTrue then okF else okT
    if !stayFeasible then return false
    let some stayBlkIdx := fi.labels.get? stayLabel | return false
    let hdrBlk := fi.fn.blocks[h]!
    let nphi := fi.nphi[h]!
    if nphi == 0 then return false
    -- Shape 1: single-block rotated loop (`h -> h`); Shape 2: header-tested (`h -> b -> h`)
    let isRotated := body.size == 1 && stayBlkIdx == h
    let (backSrc, hBody, bodyIns, loopDefs) : String × Array Instr × Array Instr × Std.HashSet String ←
      if isRotated then
        let bIns := hdrBlk.instrs.extract nphi (hdrBlk.instrs.size - 1)
        let mut defs : Std.HashSet String := {}
        for ins in hdrBlk.instrs do
          if let some r := ins.res then defs := defs.insert r
        pure (hdrBlk.label, #[], bIns, defs)
      else if body.size == 2 && stayBlkIdx != h && body.contains stayBlkIdx then
        let bBlk := fi.fn.blocks[stayBlkIdx]!
        if fi.nphi[stayBlkIdx]! != 0 || bBlk.instrs.isEmpty then return false
        match bBlk.instrs.back!.op with
        | .br tgt => if tgt != hdrBlk.label then return false
        | _ => return false
        let hBody := hdrBlk.instrs.extract nphi (hdrBlk.instrs.size - 1)
        if !hBody.all safeHeaderCmpInstr then return false
        let bIns := bBlk.instrs.extract 0 (bBlk.instrs.size - 1)
        let mut defs : Std.HashSet String := {}
        for ins in hdrBlk.instrs do
          if let some r := ins.res then defs := defs.insert r
        for ins in bBlk.instrs do
          if let some r := ins.res then defs := defs.insert r
        pure (bBlk.label, hBody, bIns, defs)
      else return false
    if !bodyIns.all (safeLoopInstr c) then return false
    for ins in bodyIns do
      if let .store _ ptr _ := ins.op then
        if mayTargetAlloca st0 fr0 bodyIns ptr then return false
    -- Unwrap condition `cv` to `icmp pred lhs rhs` (allowing `xor i1 %cmp, true`).
    let cmpSearch := hdrBlk.instrs.extract nphi (hdrBlk.instrs.size - 1)
    let some (rawPred, lhs, rhs, pol) := unwrapCmpAux cmpSearch 4 cv stayOnTrue | return false
    let isInv (v : Value) : Bool := match v with
      | .local n _ => !loopDefs.contains n
      | _ => true
    -- Classify each phi in `hdrBlk`.
    let L ← ctxL
    let phis := hdrBlk.instrs.extract 0 nphi
    -- Entry: (phiName, phiTy, backVal, affineInfo? : Option (width × step × backName))
    let mut phiInfo : Array (String × Ty × Value × Option (Nat × Nat × String)) := #[]
    for phi in phis do
      let .phi inc := phi.op | return false
      let some pname := phi.res | return false
      let some (bval, _) := inc.find? (·.2 == backSrc) | return false
      let pty := L.resolve phi.ty
      let aff? : Option (Nat × Nat × String) ← match pty, bval with
        | .int w, .local bname _ =>
          if w != 32 && w != 64 then pure none
          else if bname == pname then pure (some (w, 0, bname))
          else match bodyIns.find? (·.res == some bname) with
            | some bins => match bins.op with
              | .bin .add a b =>
                let stepVal? :=
                  if (match a with | .local an _ => an == pname | _ => false) && isInv b then some b
                  else if (match b with | .local bn _ => bn == pname | _ => false) && isInv a then some a
                  else none
                match stepVal? with
                | some sv =>
                  let (evS, evP) ← evIn fr0 sv
                  if evP.isEmpty && evS.isInt && evS.iv < 2 ^ (w - 1) then pure (some (w, evS.iv, bname))
                  else pure none
                | none => pure none
              | _ => pure none
            | none => pure none
        | _, _ => pure none
      phiInfo := phiInfo.push (pname, pty, bval, aff?)
    -- Find the induction phi referenced by `icmp`.
    let mut ivIdx? : Option (Nat × ICmp × Value × Nat × Nat × String) := none
    for (entry, idx) in phiInfo.zipIdx do
      let (pname, _, _, aff?) := entry
      let some (w, stride, bname) := aff? | continue
      if stride == 0 then continue
      let cmpName := if isRotated then bname else pname
      let matched? :=
        if (match lhs with | .local ln _ => ln == cmpName | _ => false) && isInv rhs then
          some (if pol then rawPred else negateICmp rawPred, rhs)
        else if (match rhs with | .local rn _ => rn == cmpName | _ => false) && isInv lhs then
          let fp := flipICmp rawPred
          some (if pol then fp else negateICmp fp, lhs)
        else none
      if let some (spred, bndVal) := matched? then
        if spred == .ult || spred == .ule || spred == .slt || spred == .sle || (spred == .ne && stride == 1) then
          ivIdx? := some (idx, spred, bndVal, w, stride, cmpName)
          break
    let some (ivIdx, spred, bndVal, w, stride, cmpName) := ivIdx? | return false
    -- Evaluate current induction value `iv0` and loop-invariant `bound`.
    let (iv0Raw, iv0Poi) ← evIn fr0 (.local cmpName (.int w))
    let (bndRaw, bndPoi) ← evIn fr0 bndVal
    if !iv0Poi.isEmpty || !bndPoi.isEmpty then return false
    let iv0 ← match iv0Raw with | .s sx => (.s <$> narrowS sx) | v => pure v
    let bnd ← match bndRaw with | .s sx => (.s <$> narrowS sx) | v => pure v
    let (iv0Lo, iv0Hi) := rng iv0
    let (bLo, bHi) := rng bnd
    let m := mask w
    let half := 2 ^ (w - 1)
    -- Prepare the continuing state (with `stayCond` assumed) and check no wrap-around.
    let stayCond ← if stayOnTrue then pure ce else tm (notT ce)
    let stayModel := if stayOnTrue then mt else mf
    let (_, stStay) ← onSt st0 do
      assume stayCond stayModel
      if cxDd || ddOf #[iv0, bnd] then modSt fun s => { s with pcDd := true }
    let (noWrap, _) ← onSt stStay do
      match spred with
      | .ult =>
        if stride == 1 then return true
        if bHi + stride - 1 ≤ m then return true
        mustHold (← tm (uleT (z bnd w) (Tm.c (m - stride + 1) w)))
      | .ule =>
        if bHi + stride ≤ m then return true
        mustHold (← tm (uleT (z bnd w) (Tm.c (m - stride) w)))
      | .slt =>
        if iv0Hi < half && bHi + stride - 1 < half then return true
        mustHold (← tm do andT [← ultT (z iv0 w) (Tm.c half w), ← uleT (z bnd w) (Tm.c (half - stride) w)])
      | .sle =>
        if iv0Hi < half && bHi + stride < half then return true
        mustHold (← tm do andT [← ultT (z iv0 w) (Tm.c half w), ← ultT (z bnd w) (Tm.c (half - stride) w)])
      | .ne =>
        if iv0Hi < bLo then return true
        mustHold (← tm (ultT (z iv0 w) (z bnd w)))
      | _ => return false
    if !noWrap then return false
    -- Compute exact remaining trip count `trips ≥ 1` and symbolic iteration variable `k ∈ [0, trips)`.
    let diff ← tm (binop .sub bnd iv0 w)
    let isLe := spred == .ule || spred == .sle
    let trips ←
      if isLe then
        if stride == 1 then tm (binop .add diff (.i 1) w)
        else tm do binop .add (← binop .udiv diff (.i stride) w) (.i 1) w
      else
        if stride == 1 then pure diff
        else tm do binop .add (← binop .udiv (← binop .sub diff (.i 1) w) (.i stride) w) (.i 1) w
    let tripsM1 ← tm (binop .sub trips (.i 1) w)
    let (_, tripsHi) := rng trips
    let kMax := if tripsHi > 0 then tripsHi - 1 else 0
    let loopDd := cxDd || ddOf #[iv0, bnd]
    let kRaw ← freshInt w "loop_k" loopDd
    let k := match kRaw with
      | .s sx => SV.s { sx with lo := 0, hi := min kMax sx.hi }
      | v => v
    if !loopDd then
      if let .s sx := k then
        if let some nid := sx.e.node? then
          modify fun e => { e with loopVars := e.loopVars.push nid }
    -- Helper: compute phi register values for iteration offset `offK : SV` (width `w`).
    let ivMax := if isLe then bHi else if bHi > 0 then bHi - 1 else 0
    let mkPhiRegs (offK : SV) (isExit : Bool) : EM (Array (String × (SV × Poi))) := do
      let mut vals : Array (String × (SV × Poi)) := #[]
      for (entry, idx) in phiInfo.zipIdx do
        let (pname, pty, bval, aff?) := entry
        if idx == ivIdx then
          let raw ← tm do binop .add iv0 (← binop .mul offK (.i stride) w) w
          let v := if isExit then raw else match raw with
            | .s sx =>
              let nlo := max sx.lo iv0Lo
              let nhi := min sx.hi ivMax
              if nlo ≤ nhi then SV.s { sx with lo := nlo, hi := nhi } else raw
            | v => v
          vals := vals.push (pname, (v, #[]))
        else
          match aff? with
          | some (pw, pstep, _) =>
            let (p0, pp0) ← evIn fr0 (if isRotated then bval else .local pname pty)
            if pstep == 0 then
              vals := vals.push (pname, (p0, pp0))
            else if pp0.isEmpty then
              let okp ← if pw == w then pure offK else tm (resize offK w pw)
              let pv ← tm do binop .add p0 (← binop .mul okp (.i pstep) pw) pw
              vals := vals.push (pname, (pv, #[]))
            else
              vals := vals.push (pname, (← fresh pty true, #[]))
          | none =>
            vals := vals.push (pname, (← fresh pty true, #[]))
      return vals
    -- Push the immediate exit branch (after `cnt` iterations) if feasible.
    if exFeasible then
      let exCond ← if stayOnTrue then tm (notT ce) else pure ce
      let exModel := if stayOnTrue then mf else mt
      let (_, stEx) ← onSt st0 do
        assume exCond exModel
        if cxDd then modSt fun s => { s with pcDd := true }
        goto exLabel
      pushState stEx
    -- 1. Sound body check across ALL remaining iterations `0 ≤ k < trips`.
    let kCond ← tm (ultT (z k w) (z trips w))
    let bodyRegs ← mkPhiRegs k false
    let ivK := (bodyRegs[ivIdx]!).2.1
    let ivBoundCond ← tm (if isLe then uleT (z ivK w) (z bnd w) else ultT (z ivK w) (z bnd w))
    let _ ← onSt stStay do
      assume kCond none
      assume ivBoundCond none
      modFrame fun fr => { fr with regs := bodyRegs.foldl (fun r (n, v) => r.insert n v) fr.regs }
      for ins in hBody do
        let _ ← stepAux fuel ins
      for ins in bodyIns do
        let _ ← stepAux fuel ins
    -- 2. Advance the main path past the loop to `exLabel`.
    setSt stStay
    if isRotated then
      let lastRegs ← mkPhiRegs tripsM1 false
      modFrame fun fr => { fr with regs := lastRegs.foldl (fun r (n, v) => r.insert n v) fr.regs }
      for ins in bodyIns do
        let _ ← stepAux fuel ins
      goto exLabel
    else
      let exitRegs ← mkPhiRegs trips true
      modFrame fun fr => { fr with regs := exitRegs.foldl (fun r (n, v) => r.insert n v) fr.regs }
      for ins in hBody do
        let _ ← stepAux fuel ins
      goto exLabel
    stat "affine-loops"
    return true

private def hCondbrAux (fuel : Nat) (ins : Instr) (cv : Value) (t f : String) : EM Bool := do
  match fuel with
  | 0 => abort "branch nesting depth exceeded"
  | fuel + 1 =>
    let (c, p) ← ev cv
    if !p.isEmpty then poisonUse p ins.line "branch condition"
    let ctx ← read
    let fr ← topFrame
    let fi := ctx.fis[fr.fi]!
    let loopExit? : Option (Nat × String) :=
      match fi.headerOf.get? fr.blk with
      | some h =>
        let body := (fi.body.get? h).getD {}
        let inBody (l : String) : Bool := (fi.labels.get? l).any body.contains
        let exits := [t, f].filter (!inBody ·)
        if exits.length == 1 then some (h, exits[0]!) else none
      | none => none
    let .s cx := c | do
      let goT := c.iv % 2 == 1
      let tgt := if goT then t else f
      if let some (h, ex) := loopExit? then
        if ex != tgt && ctx.unroll ≥ 64 then
          let key := (h, fr.blk)
          let cnt := fr.iters.getD key 0 + 1
          modFrame fun fr => { fr with iters := fr.iters.insert key cnt }
          if cnt > ctx.unroll then
            let ce := if goT then Tm.tt else Tm.ff
            if ← trySummarizeAffineLoopAux fuel h cv t f ce goT (!goT) none none false then return false
      goto tgt
      return false
    let ce := cx.e
    let (okT, okF, mt, mf) ← split ce
    if !okT then
      if let some (h, ex) := loopExit? then
        if ex != f && ctx.unroll ≥ 64 then
          let key := (h, fr.blk)
          let cnt := fr.iters.getD key 0 + 1
          modFrame fun fr => { fr with iters := fr.iters.insert key cnt }
          if cnt > ctx.unroll then
            if ← trySummarizeAffineLoopAux fuel h cv t f ce okT okF mt mf cx.dd then return false
      goto f
      return false
    if !okF then
      if let some (h, ex) := loopExit? then
        if ex != t && ctx.unroll ≥ 64 then
          let key := (h, fr.blk)
          let cnt := fr.iters.getD key 0 + 1
          modFrame fun fr => { fr with iters := fr.iters.insert key cnt }
          if cnt > ctx.unroll then
            if ← trySummarizeAffineLoopAux fuel h cv t f ce okT okF mt mf cx.dd then return false
      goto t
      return false
    if cx.dd || loopExit?.isNone then
      if ← tryMergeArmsAux fuel #[(t, cx.e), (f, ← tm (notT cx.e))] cx.dd then return false
    if let some (h, ex) := loopExit? then
      let key := (h, fr.blk)
      let cnt := fr.iters.getD key 0 + 1
      modFrame fun f => { f with iters := f.iters.insert key cnt }
      if cnt > ctx.unroll then
        if ← trySummarizeAffineLoopAux fuel h cv t f ce okT okF mt mf cx.dd then return false
        mark "loop unroll bound reached"
        if ex == t then assume ce mt else assume (← tm (notT ce)) mf
        if cx.dd then modSt fun s => { s with pcDd := true }
        goto ex
        return false
    let st ← getSt
    let (_, st2) ← onSt st do
      assume (← tm (notT ce)) mf
      if cx.dd then modSt fun s => { s with pcDd := true }
      goto f
    assume ce mt
    if cx.dd then modSt fun s => { s with pcDd := true }
    stat "forks"
    pushState st2
    goto t
    return false

private def hSwitchAux (fuel : Nat) (ins : Instr) (cv : Value) (dflt : String) (cases : List (Int × String)) :
    EM Bool := do
  match fuel with
  | 0 => abort "switch nesting depth exceeded"
  | fuel + 1 =>
    let (c, p) ← ev cv
    if !p.isEmpty then poisonUse p ins.line "switch condition"
    let w := match (← ctxL).resolve (valTy cv) with | .int w => w | _ => 64
    let cs := cases.map fun (v, l) => (toU v w, l)
    match c with
    | .s cx =>
      let mut conds : Array (String × Tm) := #[]
      for (v, l) in cs do
        let e ← tm (eqT cx.e (Tm.c v w))
        conds ← match conds.findIdx? (·.1 == l) with
          | some i => do pure (conds.set! i (l, ← tm (orT [conds[i]!.2, e])))
          | none => pure (conds.push (l, e))
      let nd ← if cs.isEmpty then pure Tm.tt else
        tm do andT (← cs.mapM fun (v, _) => neT cx.e (Tm.c v w))
      conds ← match conds.findIdx? (·.1 == dflt) with
        | some i => do pure (conds.set! i (dflt, ← tm (orT [conds[i]!.2, nd])))
        | none => pure (conds.push (dflt, nd))
      let mut feas := #[]
      for (l, e) in conds do
        if ← feasible e then feas := feas.push (l, e)
      if feas.isEmpty then return true
      if feas.size == 1 then
        goto feas[0]!.1
        return false
      if feas.size ≤ MERGE_MAX_STATES then
        if ← tryMergeArmsAux fuel feas cx.dd then return false
      stat "forks" (feas.size - 1)
      let st ← getSt
      for (l, e) in feas.extract 1 feas.size do
        let (_, s2) ← onSt st do
          assume e none
          modSt fun s => { s with model := none, pcDd := s.pcDd || cx.dd }
          goto l
        pushState s2
      assume feas[0]!.2 none
      modSt fun s => { s with model := none, pcDd := s.pcDd || cx.dd }
      goto feas[0]!.1
      return false
    | _ =>
      match cs.find? (·.1 == c.iv) with
      | some (_, l) => goto l
      | none => goto dflt
      return false

/-- One instruction; true when the path ends. -/
private def stepAux (fuel : Nat) (ins : Instr) : EM Bool := do
  match fuel with
  | 0 => abort "step recursion depth exceeded"
  | fuel + 1 =>
    let L ← ctxL
    let res := ins.res.getD ""
    let line := ins.line
    match ins.op with
    | .br t => goto t; return false
    | .condbr c t f => hCondbrAux fuel ins c t f
    | .switch c d cs => hSwitchAux fuel ins c d cs
    | .ret v =>
      let r ← match v with
        | some v => some <$> ev v
        | none => pure none
      let st ← getSt
      let fr := st.frames.back!
      modSt fun s =>
        let mem := fr.allocs.foldl (fun m uid =>
          match m.get? uid with
          | some am => m.insert uid { am with live := false, cells := {}, fills := #[] }
          | none => m) s.mem
        { s with frames := s.frames.pop, mem }
      if (← getSt).frames.isEmpty then
        stat "paths-completed"
        return true
      if let (some d, some r) := (fr.retDst, r) then setReg d r
      return false
    | .unreachable =>
      check "undef-use" line .t false "executed 'unreachable'"
      return true
    | .phi _ => abort s!"phi executed out of block entry (line {line})"
    | .bin op a b => hBinop ins op a b; return false
    | .fneg a =>
      let (x, p) ← ev a
      let neg (v : SV) : SV := match v with
        | .f k b => .f k (b ^^^ Sem.Float.signBit k)
        | v => v
      setReg res (match x with | .t es => .t (es.map neg) | x => neg x, p)
      return false
    | .icmp pr a b =>
      let (x, pa) ← ev a
      let (y, pb) ← ev b
      let t := L.resolve (valTy a)
      let p ← if pa.isEmpty && pb.isEmpty then pure #[] else pmerge pa pb
      match t, x, y with
      | .vec _ e, .t xs, .t ys =>
        let mut out := #[]
        for (u, v) in xs.zip ys do out := out.push (← icmp1 pr u v (L.resolve e))
        setReg res (.t out, p)
      | _, _, _ => setReg res (← icmp1 pr x y t, p)
      return false
    | .fcmp pr a b =>
      let (x, pa) ← ev a
      let (y, pb) ← ev b
      let p ← if pa.isEmpty && pb.isEmpty then pure #[] else pmerge pa pb
      let k := match elemTy L (valTy a) with | .float k => k | _ => .float
      match x, y with
      | .t xs, .t ys =>
        let mut out := #[]
        for (u, v) in xs.zip ys do out := out.push (← fcmp1 pr k u v)
        setReg res (.t out, p)
      | _, _ => setReg res (← fcmp1 pr k x y, p)
      return false
    | .select cv tv fv =>
      let (c, pc') ← ev cv
      let (x, px) ← ev tv
      let (y, py) ← ev fv
      let t := L.resolve ins.ty
      match c with
      | .t cs =>
        let et := elemTy L t
        let xs := match x with | .t es => es | _ => #[]
        let ys := match y with | .t es => es | _ => #[]
        let mut out := #[]
        for i in [0:cs.size] do
          match ← sel1 cs[i]! (xs.getD i .none) (ys.getD i .none) et with
          | some v => out := out.push v
          | none => abort s!"vector select of pointers into different allocations (line {line})"
        setReg res (.t out, ← pmerge pc' (← pmerge px py))
        return false
      | .s cx =>
        if let some v ← sel1 c x y t then
          let p ← pmerge pc' (← pmerge (← pguard px cx.e) (← pguard py (← tm (notT cx.e))))
          setReg res (v, p)
          return false
        -- fork2
        let (okT, okF, mt, mf) ← split cx.e
        if !okT then
          setReg res (y, ← pmerge pc' py)
          return false
        if !okF then
          setReg res (x, ← pmerge pc' px)
          return false
        let st ← getSt
        let (_, st2) ← onSt st do
          assume (← tm (notT cx.e)) mf
          if cx.dd then modSt fun s => { s with pcDd := true }
        assume cx.e mt
        if cx.dd then modSt fun s => { s with pcDd := true }
        stat "forks"
        let yp ← pmerge pc' py
        let setY (f : Frame) : Frame := { f with regs := f.regs.insert res (y, yp) }
        let st2 := { st2 with frames := st2.frames.modify (st2.frames.size - 1) setY }
        pushState st2
        setReg res (x, ← pmerge pc' px)
        return false
      | _ =>
        if c.iv % 2 == 1 then setReg res (x, ← pmerge pc' px)
        else setReg res (y, ← pmerge pc' py)
        return false
    | .cast op v dst =>
      let (x, px) ← ev v
      let (r, p) ← cast op x (L.resolve (valTy v)) (L.resolve dst) line
      setReg res (r, ← if p.isEmpty then pure px else pmerge px p)
      return false
    | .freeze a =>
      let (x, _) ← ev a
      setReg res (x, #[])
      return false
    | .gep srcTy base idx =>
      let (b, pb) ← ev base
      let mut evs := #[]
      for i in idx do
        let (v, p) ← ev i
        evs := evs.push (valTy i, v, p)
      let (r, p) ← gepValue b srcTy evs
      setReg res (r, ← if p.isEmpty then pure pb else pmerge pb p)
      return false
    | .load ty ptr align =>
      let (pv, pp) ← ev ptr
      ptrOrAbort pv line
      let t := L.resolve ty
      access pv pp (.i (tySize L t)) false line
      setReg res (← loadValue pv t align)
      return false
    | .store v ptr align =>
      let (x, vp) ← ev v
      let (pv, pp) ← ev ptr
      ptrOrAbort pv line
      let t := L.resolve (valTy v)
      access pv pp (.i (tySize L t)) true line
      storeValue pv t x vp align
      return false
    | .alloca aty cnt _ =>
      let mut sz := tyAlloc L aty
      if let some cv := cnt then
        let (c, _) ← ev cv
        if c.isS then abort "alloca with symbolic count"
        sz := sz * c.iv
      let st ← getSt
      let uid := st.nextUid
      let fname := (← read).fis[st.frames.back!.fi]!.fn.name
      modSt fun s => { s with nextUid := s.nextUid + 1,
                              mem := s.mem.insert uid { size := sz, name := s!"alloca %{res} ({tyStr aty}) in {fname}" } }
      modFrame fun fr => { fr with allocs := fr.allocs.push uid }
      setReg res (.p uid (.i 0), #[])
      return false
    | .atomicrmw _ ptr v _ =>
      let (pv, pp) ← ev ptr
      ptrOrAbort pv line
      let t := L.resolve (valTy v)
      access pv pp (.i (tySize L t)) true line
      if let .p uid _ := pv then
        if (← getSt).mem.contains uid then storeValue pv t (← fresh t) #[] none
      setReg res (← fresh t, #[])
      return false
    | .cmpxchg ptr cmp _ _ _ _ =>
      let (pv, pp) ← ev ptr
      ptrOrAbort pv line
      let t := L.resolve (valTy cmp)
      access pv pp (.i (tySize L t)) true line
      if let .p uid _ := pv then
        if (← getSt).mem.contains uid then storeValue pv t (← fresh t) #[] none
      let a ← fresh t
      let b ← freshInt 1 "cx"
      setReg res (.t #[a, b], #[])
      return false
    | .fence _ => return false
    | .extractelement vv iv =>
      let (vec, pv) ← ev vv
      let (i, pi) ← ev iv
      let p ← if pv.isEmpty && pi.isEmpty then pure #[] else pmerge pv pi
      let t := L.resolve ins.ty
      let es := match vec with | .t es => es | _ => #[]
      let v ← match i, t with
        | .s _, .int tw =>
          let w := match L.resolve (valTy iv) with | .int w => w | _ => 64
          let mut v ← fresh t
          for j in [0:es.size] do
            let k := es.size - 1 - j
            v ← tm do ite (← icmp .eq i (.i k) w) es[k]! v tw
          pure v
        | .s _, _ => fresh t
        | _, _ => if i.iv < es.size then pure es[i.iv]! else fresh t
      setReg res (v, p)
      return false
    | .insertelement vv evv iv =>
      let (vec, pv) ← match vv with
        | .undef t => pure (← fresh t true "undef", #[])
        | _ => ev vv
      let (e, pe) ← ev evv
      let (i, pi) ← ev iv
      let p ← pmerge pv (← pmerge pe pi)
      let t := L.resolve ins.ty
      let et := elemTy L t
      let es := match vec with | .t es => es | _ => #[]
      match i with
      | .s _ =>
        let w := match L.resolve (valTy iv) with | .int w => w | _ => 64
        let mut out := #[]
        for k in [0:es.size] do
          let c ← tm (icmp .eq i (.i k) w)
          match ← sel1 c e es[k]! et with
          | some v => out := out.push v
          | none => out := out.push (← fresh et)
        setReg res (.t out, p)
      | _ =>
        setReg res (.t (if i.iv < es.size then es.set! i.iv e else es), p)
      return false
    | .shufflevector av bv mask =>
      let (a, pa) ← ev av
      let aLen := match a with | .t es => es.size | _ => 0
      let needB := mask.any fun | some k => k ≥ aLen | none => false
      let (b, pb) ← if needB then ev bv else pure (.t #[], #[])
      let allv := (match a with | .t es => es | _ => #[]) ++ (match b with | .t es => es | _ => #[])
      let et := elemTy L ins.ty
      let out := mask.toArray.map fun m => match m with
        | some k => if k < allv.size then allv[k]! else zeroOf L et
        | none => zeroOf L et
      setReg res (.t out, ← if pa.isEmpty && pb.isEmpty then pure #[] else pmerge pa pb)
      return false
    | .extractvalue av idx =>
      let (a, pa) ← ev av
      let mut x := a
      for k in idx do
        x := match x with | .t es => es.getD k .none | _ => .none
      setReg res (x, pa)
      return false
    | .insertvalue av evv idx =>
      let (a, pa) ← match av with
        | .undef t => pure (← fresh t true "undef", #[])
        | _ => ev av
      let (e, pe) ← ev evv
      setReg res (insPath a idx e, ← if pa.isEmpty && pe.isEmpty then pure #[] else pmerge pa pe)
      return false
    | .call callee _ args _ =>
      if callee.startsWith "airlean." || callee.isEmpty then abort "indirect call"
      let mut evs := #[]
      for a in args do evs := evs.push (← ev a)
      let c ← read
      match c.fnIdx.get? callee with
      | some fidx =>
        let st ← getSt
        if st.frames.size > 64 then abort "call depth > 64"
        let fi := c.fis[fidx]!
        let regs := (fi.fn.params.zip evs.toList).foldl (fun r (p, v) => r.insert p.name v) {}
        modSt fun s => { s with frames := s.frames.push { fi := fidx, blk := 0, ip := 0, regs, retDst := ins.res } }
        return false
      | none =>
        let fr ← topFrame
        let fi := c.fis[fr.fi]!
        let r ← callIntrinsic ins fi callee (args.toArray.map fun a => L.resolve (valTy a)) evs args
        if ins.res.isSome then
          let r ← match r with
            | some r => pure r
            | none => do pure (← fresh ins.ty, #[])
          setReg res r
        return false

end

/-- Run the instructions of one merge sub-path's block (`try_merge`'s inner loop). -/
def mergeBlock (fi : FnInfo) : EM Unit := mergeBlockAux 1000 fi

def tryMergeArms (arms : Array (String × Tm)) (armDd : Bool) : EM Bool := tryMergeArmsAux 1000 arms armDd

/-- Soundly summarize a canonical counted affine loop (single-block rotated `h -> h` or
two-block header-tested `h -> b -> h`) when its remaining iterations exceed `unroll`.
Checks all remaining iterations `k ∈ [0, trips)` symbolically in one body pass and advances
the state to the loop exit with exact affine phi values and sound `fresh` over-approximations
for non-affine accumulators. Returns `false` if any precondition is not met. -/
def trySummarizeAffineLoop (h : Nat) (cv : Value) (t f : String) (ce : Tm)
    (okT okF : Bool) (mt mf : Option Model) (cxDd : Bool) : EM Bool :=
  trySummarizeAffineLoopAux 1000 h cv t f ce okT okF mt mf cxDd

def hCondbr (ins : Instr) (cv : Value) (t f : String) : EM Bool := hCondbrAux 1000 ins cv t f

def hSwitch (ins : Instr) (cv : Value) (dflt : String) (cases : List (Int × String)) : EM Bool :=
  hSwitchAux 1000 ins cv dflt cases

/-- One instruction; true when the path ends. -/
def step (ins : Instr) : EM Bool := stepAux 1000 ins

/-- `ops.execute`: run the current path until it ends. -/
def execute : EM Unit := do
  let c ← read
  let limit := c.maxPathSteps
  repeat
    let st ← getSt
    let fr := st.frames.back!
    let blk := c.fis[fr.fi]!.fn.blocks[fr.blk]!
    let some ins := blk.instrs[fr.ip]? | abort "block without terminator"
    let steps := st.steps + 1
    modSt fun s => { s with steps, frames := s.frames.modify (s.frames.size - 1) fun f => { f with ip := f.ip + 1 } }
    if steps % 1024 == 0 then
      stat "steps" 1024
      checkBudget
      if steps > limit then abort "path step budget"
    if ← step ins then return

def runPath : EM Unit := do
  try execute catch ex =>
    match ex with
    | .abort why => mark s!"path abandoned: {why}"
    | ex => throw ex

/-- Pop the highest-priority pending state: prefer the most recent state targeting an uncovered
block (SAGE-style block novelty), falling back to LIFO DFS when all queued targets are covered. -/
def popNextState : EM St :=
  modifyGet fun e =>
    let n := e.stack.size
    let scanLim := min n 256
    let rec findUncovered (idx rem : Nat) : Option Nat :=
      match rem with
      | 0 => none
      | r + 1 =>
        let s := e.stack[idx]!
        let uncovered := match s.frames.back? with
          | some fr => !e.coveredBlocks.contains (fr.fi, fr.blk)
          | none => false
        if uncovered then some idx else findUncovered (idx - 1) r
    match findUncovered (n - 1) scanLim with
    | some idx => (e.stack[idx]!, { e with stack := e.stack.eraseIdx! idx })
    | none => (e.stack.back!, { e with stack := e.stack.pop })

def explore : EM Unit := do
  while !(← get).stack.isEmpty do
    checkBudget
    let s ← popNextState
    modify fun e => { e with paths := e.paths + 1 }
    if (← get).paths > (← read).maxPaths then throw (.budget "path budget")
    if let some fr := s.frames.back? then
      modify fun e => { e with coveredBlocks := e.coveredBlocks.insert (fr.fi, fr.blk) }
    setSt s
    runPath

/-- `Engine.run`: explore the paths depth first. -/
def run : EM Unit := do
  let st ← try some <$> initialState catch ex =>
    match ex with
    | .abort why => do mark s!"setup: {why}"; pure none
    | ex => throw ex
  let some st := st | return
  modify fun e => { e with stack := #[st], exploring := true }
  try explore catch ex =>
    match ex with
    | .budget why =>
      mark why
      stat "paths-left" (← get).stack.size
    | ex => throw ex
  modify fun e => { e with exploring := false }
  sync #[]
  modify fun e => { e with stats := (e.stats.filter (·.1 != "paths")).push ("paths", e.paths) }

end AIRLean.Symb.Search
