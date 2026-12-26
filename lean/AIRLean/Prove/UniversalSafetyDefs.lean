import Lean.Data.Json
import AIRLean.JsonUtil
import Std.Data.HashMap
import Std.Data.HashSet
import AIRLean.IR.Syntax
import AIRLean.IR.CFG
import AIRLean.Prove.SweepDisjointDefs
import AIRLean.Symb.DiffBound
import AIRLean.Overflow.ShiftAlignCheckDefs
import AIRLean.Verdict.BarrierLint
import AIRLean.Check.Race

namespace AIRLean.Prove.UniversalSafety
open Lean (Json)
open AIRLean.JsonUtil AIRLean.IR AIRLean.Prove.SweepDisjoint AIRLean.Symb
open AIRLean.Overflow AIRLean.Verdict.BarrierLint AIRLean.Check.Race

/-- Affine memory access into buffer slot `bufSlot` of size `bufBytes`, covering
`[byteStart tid it, byteEnd tid it)`. -/
structure AffineAccess where
  bufSlot    : Nat := 0
  base       : Nat := 0
  strideTid  : Nat
  strideIter : Nat := 0
  offset     : Nat := 0
  elemBytes  : Nat
  bufBytes   : Nat
  isWrite    : Bool := false
  alignBytes : Nat := 1
  deriving Repr, BEq, DecidableEq, Inhabited

def AffineAccess.byteStart (acc : AffineAccess) (tid it : Nat) : Nat :=
  acc.base + tid * acc.strideTid + it * acc.strideIter + acc.offset

def AffineAccess.byteEnd (acc : AffineAccess) (tid it : Nat) : Nat :=
  acc.byteStart tid it + acc.elemBytes

def checkAffineBoundsB (maxTid maxIter : Nat) (acc : AffineAccess) : Bool :=
  if maxTid == 0 || maxIter == 0 then true
  else decide (acc.byteEnd (maxTid - 1) (maxIter - 1) ≤ acc.bufBytes)

def checkAllAffineBoundsB (maxTid maxIter : Nat) (accs : List AffineAccess) : Bool :=
  accs.all (checkAffineBoundsB maxTid maxIter)

def checkAffineAlignB (acc : AffineAccess) : Bool :=
  alignOkB acc.base acc.alignBytes && alignOkB acc.strideTid acc.alignBytes &&
  alignOkB acc.strideIter acc.alignBytes && alignOkB acc.offset acc.alignBytes

/-- Certified difference-bound (DBM) OOB-impossibility obligation reusing `Symb/DiffBound.lean`. -/
structure DiffBoundOobCert where
  guardCs  : Array DiffConstraint
  addrVar  : Nat
  boundVar : Nat
  cycle    : DiffCycleCert
  deriving Repr, BEq, DecidableEq, Inhabited

def DiffBoundOobCert.allConstraints (c : DiffBoundOobCert) : Array DiffConstraint :=
  c.guardCs.push { lhs := c.boundVar, rhs := c.addrVar, bound := -1 }

def checkDiffBoundOobB (c : DiffBoundOobCert) : Bool :=
  checkNegCycleB c.allConstraints c.cycle

/-- Thread-parameterized memory access on `alloc` in `addrSpace` (1=device, 3=threadgroup). -/
structure ThreadWriteSpec where
  alloc      : Nat
  addrSpace  : Nat := 1
  base       : Nat := 0
  strideTid  : Nat
  spanBytes  : Nat
  isWrite    : Bool := true
  epoch      : Nat := 0
  deriving Repr, BEq, DecidableEq, Inhabited

def ThreadWriteSpec.byteLo (w : ThreadWriteSpec) (t : Nat) : Nat := w.base + t * w.strideTid
def ThreadWriteSpec.byteHi (w : ThreadWriteSpec) (t : Nat) : Nat := w.base + t * w.strideTid + w.spanBytes
def ThreadWriteSpec.globalHi (w : ThreadWriteSpec) (gridDim : Nat) : Nat :=
  if gridDim == 0 then w.base else w.base + (gridDim - 1) * w.strideTid + w.spanBytes

def specsDisjointPairB (gridDim : Nat) (w1 w2 : ThreadWriteSpec) : Bool :=
  if gridDim ≤ 1 then true
  else if w1.alloc != w2.alloc then true
  else if !w1.isWrite && !w2.isWrite then true
  else
    decide (w1.globalHi gridDim ≤ w2.base) || decide (w2.globalHi gridDim ≤ w1.base) ||
    (w1.strideTid == w2.strideTid &&
      decide (w1.base + w1.spanBytes ≤ w2.base + w1.strideTid) &&
      decide (w2.base + w2.spanBytes ≤ w1.base + w1.strideTid))

def checkAffineDrfB (gridDim : Nat) (writes : List ThreadWriteSpec) : Bool :=
  writes.all fun w1 => writes.all fun w2 => specsDisjointPairB gridDim w1 w2

def ThreadWriteSpec.toSpanItem (w : ThreadWriteSpec) (t : Nat) : SpanItem :=
  { alloc := w.alloc, lo := w.byteLo t, hi := w.byteHi t, owner := t, isWrite := w.isWrite }

def expandThreadSpans (gridDim : Nat) (writes : List ThreadWriteSpec) : List SpanItem :=
  writes.flatMap fun w => (List.range gridDim).map fun t => w.toSpanItem t

def checkSweepDrfB (gridDim : Nat) (writes : List ThreadWriteSpec) : Bool :=
  allDisjointSweep (expandThreadSpans gridDim writes)

def sweepBudget : Nat := 4096

def checkUniversalDrfB (gridDim : Nat) (writes : List ThreadWriteSpec) : Bool :=
  checkAffineDrfB gridDim writes ||
  (decide (gridDim * writes.length ≤ sweepBudget) && checkSweepDrfB gridDim writes)

structure BarrierEpochSpec where
  epoch    : Nat
  memFlags : Nat
  deriving Repr, BEq, DecidableEq, Inhabited

def barrierSeparatedB (barriers : List BarrierEpochSpec) (w1 w2 : ThreadWriteSpec) : Bool :=
  (w1.addrSpace == w2.addrSpace) &&
  barriers.any fun b =>
    (decide (w1.epoch ≤ b.epoch ∧ b.epoch < w2.epoch) ||
     decide (w2.epoch ≤ b.epoch ∧ b.epoch < w1.epoch)) &&
    flagsCover b.memFlags w1.addrSpace

def checkEpochDrfB (tgSize : Nat) (writes : List ThreadWriteSpec) (barriers : List BarrierEpochSpec) : Bool :=
  writes.all fun w1 => writes.all fun w2 =>
    specsDisjointPairB tgSize w1 w2 || barrierSeparatedB barriers w1 w2

inductive LoopDir where
  | ascending | descending
  deriving Repr, BEq, DecidableEq, Inhabited

structure LoopMeasureCert where
  loopName  : String := ""
  dir       : LoopDir := .ascending
  initBound : Int
  stepDelta : Int
  exitBound : Int
  bitWidth  : Nat := 64
  deriving Repr, BEq, DecidableEq, Inhabited

def LoopMeasureCert.rank (cert : LoopMeasureCert) (c : Int) : Nat :=
  match cert.dir with
  | .ascending => if c < cert.exitBound then (cert.exitBound - c).toNat else 0
  | .descending => if cert.exitBound < c then (c - cert.exitBound).toNat else 0

def LoopMeasureCert.maxSteps (cert : LoopMeasureCert) : Nat :=
  if cert.stepDelta ≤ 0 then 0
  else
    let span : Nat := match cert.dir with
      | .ascending => if cert.initBound < cert.exitBound then (cert.exitBound - cert.initBound).toNat else 0
      | .descending => if cert.exitBound < cert.initBound then (cert.initBound - cert.exitBound).toNat else 0
    (span + cert.stepDelta.toNat - 1) / cert.stepDelta.toNat

def LoopMeasureCert.stepsFrom (cert : LoopMeasureCert) (c0 : Int) : Nat :=
  if cert.stepDelta ≤ 0 then 0
  else (cert.rank c0 + cert.stepDelta.toNat - 1) / cert.stepDelta.toNat

def checkLoopTerminatesB (cert : LoopMeasureCert) : Bool :=
  decide (0 < cert.stepDelta ∧ 0 < cert.bitWidth) &&
  (if cert.bitWidth == 32 && cert.dir == .ascending && decide (0 < cert.exitBound) then
     !loopCounterCanWrap32B cert.exitBound cert.stepDelta
   else true)

def checkTopoOrderB (g : CFG.Graph) (topo : Array Nat) : Bool :=
  (topo.size == g.size) &&
  CFG.allBelow g.size fun u =>
    decide (topo[u]! < g.size) &&
    (g[u]!).toList.all fun v => decide (v < g.size ∧ topo[u]! < topo[v]!)

/-- Total Kahn topological sort returning a candidate rank array (verified by `checkTopoOrderB`). -/
def computeTopoOrder? (g : CFG.Graph) : Option (Array Nat) := Id.run do
  let n := g.size
  let mut indeg : Array Nat := Array.replicate n 0
  for u in [0:n] do
    for v in g[u]! do
      if v < n then indeg := indeg.modify v (· + 1)
  let mut queue : Array Nat := #[]
  for u in [0:n] do
    if indeg[u]! == 0 then queue := queue.push u
  let mut head := 0; let mut assigned := 0
  let mut topo : Array Nat := Array.replicate n n
  for _ in [0:n] do
    if head < queue.size then
      let u := queue[head]!; head := head + 1
      topo := topo.set! u assigned; assigned := assigned + 1
      for v in g[u]! do
        if v < n then
          let d := indeg[v]! - 1; indeg := indeg.set! v d
          if d == 0 then queue := queue.push v
  return if assigned == n then some topo else none

def isAcyclicCfgB (g : CFG.Graph) : Bool :=
  match computeTopoOrder? g with | some topo => checkTopoOrderB g topo | none => false

def isAcyclicFuncB (fn : IR.Function) : Bool :=
  match CFG.graph fn with | some g => (g.size == fn.blocks.size) && isAcyclicCfgB g | none => false

private def cfgReachable (g : CFG.Graph) (src dst : Nat) : Bool := Id.run do
  let n := g.size
  if src ≥ n || dst ≥ n then return false
  let mut seen := Array.replicate n false
  let mut todo := #[src]
  let mut fuel := n + g.foldl (fun a ss => a + ss.size) 0 + 2
  while h : todo.size > 0 do
    if fuel = 0 then break
    fuel := fuel - 1
    let x := todo[todo.size - 1]; todo := todo.pop
    if x == dst then return true
    if x ≥ n || seen[x]! then continue
    seen := seen.set! x true
    todo := todo ++ g[x]!
  return false

private def removeCfgEdges (g : CFG.Graph) (edges : List (Nat × Nat)) : CFG.Graph :=
  (Array.range g.size).map fun u => g[u]!.filter fun v => !edges.contains (u, v)

private def findBackEdges (g : CFG.Graph) : List (Nat × Nat) := Id.run do
  let n := g.size
  let mut out : List (Nat × Nat) := []
  for u in [0:n] do
    for v in g[u]! do
      if v < n && v ≤ u && cfgReachable g v u && !out.contains (u, v) then
        out := out ++ [(u, v)]
  return out

private def buildDefMap (fn : IR.Function) : Std.HashMap String Instr := Id.run do
  let mut m : Std.HashMap String Instr := {}
  for blk in fn.blocks do
    for ins in blk.instrs do
      if let some r := ins.res then m := m.insert r ins
  return m

private def intTyWidth? : Ty → Option Nat | .int w => some w | _ => none

private def matchStepInstr? (defs : Std.HashMap String Instr) (ivName nextName : String) :
    Option (LoopDir × Int) :=
  let mk (c : Int) (posDir negDir : LoopDir) :=
    if c > 0 then some (posDir, c) else if c < 0 then some (negDir, -c) else none
  match defs.get? nextName with
  | some { op := .bin .add (.local n _) (.int _ c), .. }
  | some { op := .bin .add (.int _ c) (.local n _), .. } =>
    if n == ivName then mk c .ascending .descending else none
  | some { op := .bin .sub (.local n _) (.int _ c), .. } =>
    if n == ivName then mk c .descending .ascending else none
  | _ => none

private def matchExitBound? (defs : Std.HashMap String Instr) (blk : Block)
    (ivName nextName : String) (dir : LoopDir) (stepDelta : Int)
    (inLoopLbls : List String) : Option Int :=
  match blk.instrs.back? with
  | some { op := .condbr (.local condName _) tLbl fLbl, .. } =>
    match defs.get? condName with
    | some { op := .icmp pred a b, .. } =>
      let stayOnTrue := inLoopLbls.contains tLbl && !inLoopLbls.contains fLbl
      let stayOnFalse := inLoopLbls.contains fLbl && !inLoopLbls.contains tLbl
      if !stayOnTrue && !stayOnFalse then none
      else
        let flipPred : ICmp → ICmp
          | .eq => .eq | .ne => .ne | .ult => .ugt | .ule => .uge | .ugt => .ult
          | .uge => .ule | .slt => .sgt | .sle => .sge | .sgt => .slt | .sge => .sle
        let negPred : ICmp → ICmp
          | .eq => .ne | .ne => .eq | .ult => .uge | .ule => .ugt | .ugt => .ule
          | .uge => .ult | .slt => .sge | .sle => .sgt | .sgt => .sle | .sge => .slt
        let raw? : Option (ICmp × Int) := match a, b with
          | .local n _, .int _ c => if n == ivName || n == nextName then some (pred, c) else none
          | .int _ c, .local n _ => if n == ivName || n == nextName then some (flipPred pred, c) else none
          | _, _ => none
        match raw? with
        | none => none
        | some (p0, bound) =>
          match dir, (if stayOnTrue then p0 else negPred p0) with
          | .ascending, .ult | .ascending, .slt => some bound
          | .ascending, .ule | .ascending, .sle => some (bound + 1)
          | .ascending, .ne => if stepDelta == 1 then some bound else none
          | .descending, .ugt | .descending, .sgt => some bound
          | .descending, .uge | .descending, .sge => some (bound - 1)
          | .descending, .ne => if stepDelta == 1 then some bound else none
          | _, _ => none
    | _ => none
  | _ => none

private def extractBackEdgeMeasure? (fn : IR.Function) (g : CFG.Graph)
    (defs : Std.HashMap String Instr) (latchIdx headerIdx : Nat) : Option LoopMeasureCert := Id.run do
  let some headerBlk := fn.blocks[headerIdx]? | return none
  let some latchBlk := fn.blocks[latchIdx]? | return none
  let mut loopLbls : List String := []
  for i in [0:fn.blocks.size] do
    if cfgReachable g headerIdx i && cfgReachable g i latchIdx then
      loopLbls := fn.blocks[i]!.label :: loopLbls
  for ins in headerBlk.instrs do
    let some ivName := ins.res | continue
    let some bw := intTyWidth? ins.ty | continue
    let .phi incoming := ins.op | continue
    let mut backVal? : Option String := none
    let mut initVal? : Option Int := none
    for (v, lbl) in incoming do
      if lbl == latchBlk.label then
        if let .local nextName _ := v then backVal? := some nextName
      else if let .int _ c := v then initVal? := some c
    let some nextName := backVal? | continue
    let some (dir, delta) := matchStepInstr? defs ivName nextName | continue
    let some exitBound :=
      (matchExitBound? defs headerBlk ivName nextName dir delta loopLbls) <|>
      (matchExitBound? defs latchBlk ivName nextName dir delta loopLbls) | continue
    let some initBound := initVal? | continue
    let initConsistent := match dir with
      | .ascending => decide (initBound ≤ exitBound)
      | .descending => decide (exitBound ≤ initBound)
    if !initConsistent then continue
    let cert : LoopMeasureCert :=
      { loopName := s!"{fn.name}:{headerBlk.label}<-{latchBlk.label}", dir, initBound,
        stepDelta := delta, exitBound, bitWidth := bw }
    if checkLoopTerminatesB cert then return some cert
  return none

def extractFuncLoopMeasures (fn : IR.Function) : Option (List LoopMeasureCert) := do
  let g ← CFG.graph fn
  if g.size != fn.blocks.size then none
  else if isAcyclicCfgB g then some []
  else
    let backEdges := findBackEdges g
    if backEdges.isEmpty || !isAcyclicCfgB (removeCfgEdges g backEdges) then none
    else
      let defs := buildDefMap fn
      backEdges.mapM fun (latch, header) => extractBackEdgeMeasure? fn g defs latch header

def checkFuncLoopMeasuresB (fn : IR.Function) : Bool :=
  match extractFuncLoopMeasures fn with | some certs => certs.all checkLoopTerminatesB | none => false

def tyByteSizeAux (m : IR.Module) : Nat → Ty → Option Nat
  | 0, _ => none
  | fuel + 1, t =>
    match t with
    | .int bits => if bits == 0 then none else some ((bits + 7) / 8)
    | .float fk => some (fk.bits / 8)
    | .ptr _ _ => some 8
    | .vec n elem | .arr n elem => (tyByteSizeAux m fuel elem).map (n * ·)
    | .struct fields _ => (fields.mapM (tyByteSizeAux m fuel)).map (·.foldl (· + ·) 0)
    | .named name => (m.types.lookup name).bind (tyByteSizeAux m fuel)
    | _ => none

def tyByteSize? (m : IR.Module) (t : Ty) : Option Nat := tyByteSizeAux m 16 t

private structure SymAff where
  const : Nat := 0
  tidCoeff : Nat := 0
  iterCoeff : Nat := 0
  deriving Repr, BEq, Inhabited

private def SymAff.add (a b : SymAff) : SymAff :=
  { const := a.const + b.const, tidCoeff := a.tidCoeff + b.tidCoeff, iterCoeff := a.iterCoeff + b.iterCoeff }

private def SymAff.scale (k : Nat) (a : SymAff) : SymAff :=
  { const := k * a.const, tidCoeff := k * a.tidCoeff, iterCoeff := k * a.iterCoeff }

private structure SymPtr where
  bufSlot : Nat
  addrSpace : Nat
  bufBytes : Nat
  byteOff : SymAff
  deriving Repr, BEq, Inhabited

private def evalSymAff (env : Std.HashMap String SymAff) : Value → Option SymAff
  | .int _ c => if c ≥ 0 then some { const := c.toNat } else none
  | .local n _ => env.get? n
  | _ => none

private def evalSymPtr (penv : Std.HashMap String SymPtr) : Value → Option SymPtr
  | .local n _ => penv.get? n
  | _ => none

/-- Conservative IR-level extractor scanning all loads, stores, atomics, and barriers in `fn`. -/
def extractIrSafetySpecs (m : IR.Module) (fn : IR.Function)
    (bufSizes : List (Nat × Nat)) (maxIter : Nat) :
    List AffineAccess × List ThreadWriteSpec × List BarrierEpochSpec × List String := Id.run do
  let mut affEnv : Std.HashMap String SymAff := {}
  let mut ptrEnv : Std.HashMap String SymPtr := {}
  let mut tidVecNames : Std.HashSet String := {}
  let params := fn.params.toArray
  match m.kernels.find? (·.name == fn.name) with
  | some kinfo =>
    for ka in kinfo.args do
      let some p := params[ka.index]? | continue
      match ka.kind with
      | .builtin =>
        if varyingBuiltins.contains (ka.builtin.getD "") then
          match p.ty with
          | .int _ => affEnv := affEnv.insert p.name { tidCoeff := 1 }
          | .vec _ (.int _) => tidVecNames := tidVecNames.insert p.name
          | _ => pure ()
      | .buffer | .threadgroup =>
        let slot := ka.location.getD ka.index
        let as := ka.addressSpace.getD (match p.ty with | .ptr _ a => a | _ => 1)
        if let some sz := (bufSizes.lookup slot) <|> ka.bufferSize then
          ptrEnv := ptrEnv.insert p.name { bufSlot := slot, addrSpace := as, bufBytes := sz, byteOff := {} }
      | _ => pure ()
  | none =>
    let mut slot : Nat := 0
    for p in fn.params do
      let isTidName := p.name == "tid" || p.name == "gid" || p.name.startsWith "tid"
      match p.ty with
      | .ptr _ as =>
        if let some sz := bufSizes.lookup slot then
          ptrEnv := ptrEnv.insert p.name { bufSlot := slot, addrSpace := as, bufBytes := sz, byteOff := {} }
        slot := slot + 1
      | .int _ => if isTidName then affEnv := affEnv.insert p.name { tidCoeff := 1 }
      | .vec _ (.int _) => if isTidName then tidVecNames := tidVecNames.insert p.name
      | _ => pure ()
  let defs := buildDefMap fn
  for blk in fn.blocks do
    for ins in blk.instrs do
      let some r := ins.res | continue
      if let .phi incoming := ins.op then
        let hasZeroInit := incoming.any fun (v, _) => match v with | .int _ 0 => true | _ => false
        let stepOpt := incoming.findSome? fun (v, _) =>
          match v with
          | .local nxt _ =>
            match matchStepInstr? defs r nxt with
            | some (.ascending, d) => if d > 0 then some d.toNat else none
            | _ => none
          | _ => none
        if hasZeroInit then
          if let some d := stepOpt then
            affEnv := affEnv.insert r { const := 0, tidCoeff := 0, iterCoeff := d }
  let mut accesses : List AffineAccess := []
  let mut writes : List ThreadWriteSpec := []
  let mut barriers : List BarrierEpochSpec := []
  let mut unresolved : List String := []
  let mut curEpoch : Nat := 0
  let mkMem (p : SymPtr) (eb : Nat) (isWrite : Bool) (align : Option Nat) (epoch : Nat) :
      AffineAccess × ThreadWriteSpec :=
    let span := if maxIter == 0 then 0 else (maxIter - 1) * p.byteOff.iterCoeff + eb
    ({ bufSlot := p.bufSlot, base := p.byteOff.const, strideTid := p.byteOff.tidCoeff,
       strideIter := p.byteOff.iterCoeff, offset := 0, elemBytes := eb,
       bufBytes := p.bufBytes, isWrite, alignBytes := align.getD 1 },
     { alloc := p.bufSlot, addrSpace := p.addrSpace, base := p.byteOff.const,
       strideTid := p.byteOff.tidCoeff, spanBytes := span, isWrite, epoch })
  for blk in fn.blocks do
    for ins in blk.instrs do
      match ins.op with
      | .extractelement (.local v _) (.int _ 0) =>
        if tidVecNames.contains v then
          if let some r := ins.res then affEnv := affEnv.insert r { tidCoeff := 1 }
      | .cast .zext v _ | .cast .sext v _ | .cast .trunc v _ =>
        if let some r := ins.res then
          if let some a := evalSymAff affEnv v then affEnv := affEnv.insert r a
      | .cast .bitcast v _ | .cast .addrspacecast v _ =>
        if let some r := ins.res then
          if let some p := evalSymPtr ptrEnv v then ptrEnv := ptrEnv.insert r p
      | .bin .add a b =>
        if let some r := ins.res then
          if let (some ea, some eb) := (evalSymAff affEnv a, evalSymAff affEnv b) then
            affEnv := affEnv.insert r (ea.add eb)
      | .bin .mul a b =>
        if let some r := ins.res then
          if let (some ea, some eb) := (evalSymAff affEnv a, evalSymAff affEnv b) then
            if ea.tidCoeff == 0 && ea.iterCoeff == 0 then affEnv := affEnv.insert r (eb.scale ea.const)
            else if eb.tidCoeff == 0 && eb.iterCoeff == 0 then affEnv := affEnv.insert r (ea.scale eb.const)
      | .bin .shl a (.int _ sh) =>
        if let some r := ins.res then
          if sh ≥ 0 && sh < 32 then
            if let some ea := evalSymAff affEnv a then affEnv := affEnv.insert r (ea.scale (2 ^ sh.toNat))
      | .gep srcTy base idxs =>
        if let some r := ins.res then
          if let some p := evalSymPtr ptrEnv base then
            let step? : Option (Ty × Value) := match idxs with
              | [idxVal] => some (srcTy, idxVal)
              | [.int _ 0, idxVal] => match m.resolve srcTy with
                | .arr _ elemTy | .vec _ elemTy => some (elemTy, idxVal)
                | _ => none
              | _ => none
            if let some (et, idxVal) := step? then
              if let (some eb, some idxAff) := (tyByteSize? m et, evalSymAff affEnv idxVal) then
                ptrEnv := ptrEnv.insert r { p with byteOff := p.byteOff.add (idxAff.scale eb) }
      | .load ty ptr align =>
        match evalSymPtr ptrEnv ptr, tyByteSize? m ty with
        | some p, some eb =>
          let (acc, ws) := mkMem p eb false align curEpoch
          accesses := accesses ++ [acc]; writes := writes ++ [ws]
        | _, _ => unresolved := unresolved ++ [s!"line {ins.line}: unresolved load address or type size"]
      | .store v ptr align =>
        let vTy : Ty := match v with
          | .local _ t | .global _ t | .int t _ | .float t _ | .null t
          | .undef t | .poison t | .zero t | .agg t _ | .cexpr t _ => t
          | .md _ => .void
        match evalSymPtr ptrEnv ptr, tyByteSize? m vTy with
        | some p, some eb =>
          let (acc, ws) := mkMem p eb true align curEpoch
          accesses := accesses ++ [acc]; writes := writes ++ [ws]
        | _, _ => unresolved := unresolved ++ [s!"line {ins.line}: unresolved store address or value type size"]
      | .atomicrmw _ _ _ _ | .cmpxchg _ _ _ _ _ _ =>
        unresolved := unresolved ++ [s!"line {ins.line}: atomic memory operation requires atomic race proof"]
      | .call callee _ args _ =>
        if isBarrierName callee then
          let fl : Nat := match args with | .int _ c :: _ => if c ≥ 0 then c.toNat else 0 | _ => 3
          barriers := barriers ++ [{ epoch := curEpoch, memFlags := fl }]
          curEpoch := curEpoch + 1
      | _ => pure ()
  return (accesses, writes, barriers, unresolved)

structure UniversalSafetyCert where
  kernel      : String
  gridDim     : Nat
  maxIter     : Nat
  accesses    : List AffineAccess
  diffBounds  : List DiffBoundOobCert := []
  writes      : List ThreadWriteSpec
  barriers    : List BarrierEpochSpec := []
  useEpochDrf : Bool := false
  loops       : List LoopMeasureCert
  deriving Repr, BEq, DecidableEq, Inhabited

def checkUniversalSafetyB (cert : UniversalSafetyCert) : Bool :=
  checkAllAffineBoundsB cert.gridDim cert.maxIter cert.accesses &&
  cert.diffBounds.all checkDiffBoundOobB &&
  (if cert.useEpochDrf then checkEpochDrfB cert.gridDim cert.writes cert.barriers
   else checkUniversalDrfB cert.gridDim cert.writes) &&
  cert.loops.all checkLoopTerminatesB

private def optD {α : Type} (j : Json) (k : String) (d : α) (req : Json → String → Except String α) :
    Except String α :=
  if (jFirst? j [k]).isNone then .ok d else req j k

def AffineAccess.toJson (a : AffineAccess) : Json :=
  Json.mkObj [("bufSlot", .num a.bufSlot), ("base", .num a.base), ("strideTid", .num a.strideTid),
    ("strideIter", .num a.strideIter), ("offset", .num a.offset), ("elemBytes", .num a.elemBytes),
    ("bufBytes", .num a.bufBytes), ("isWrite", .bool a.isWrite), ("alignBytes", .num a.alignBytes)]

def AffineAccess.ofJson? (j : Json) : Except String AffineAccess := do
  pure { bufSlot := ← optD j "bufSlot" 0 reqNat, base := ← optD j "base" 0 reqNat,
         strideTid := ← reqNat j "strideTid", strideIter := ← optD j "strideIter" 0 reqNat,
         offset := ← optD j "offset" 0 reqNat, elemBytes := ← reqNat j "elemBytes",
         bufBytes := ← reqNat j "bufBytes", isWrite := ← optD j "isWrite" false reqBool,
         alignBytes := ← optD j "alignBytes" 1 reqNat }

def DiffConstraint.toJson (c : DiffConstraint) : Json :=
  Json.mkObj [("lhs", .num c.lhs), ("rhs", .num c.rhs), ("bound", .num c.bound)]

def DiffConstraint.ofJson? (j : Json) : Except String DiffConstraint := do
  pure { lhs := ← reqNat j "lhs", rhs := ← reqNat j "rhs", bound := ← reqInt j "bound" }

def DiffBoundOobCert.toJson (c : DiffBoundOobCert) : Json :=
  Json.mkObj [("guardCs", .arr (c.guardCs.map DiffConstraint.toJson)),
    ("addrVar", .num c.addrVar), ("boundVar", .num c.boundVar), ("cycle", jNatArr c.cycle)]

def DiffBoundOobCert.ofJson? (j : Json) : Except String DiffBoundOobCert := do
  let gs ← (← optD j "guardCs" [] reqArr).mapM DiffConstraint.ofJson?
  let cyc ← (← optD j "cycle" [] reqArr).mapM fun v =>
    match asNat? v with
    | some n => .ok n
    | none => .error s!"'cycle': expected non-negative integer, got {v.compress}"
  pure { guardCs := gs.toArray, addrVar := ← reqNat j "addrVar",
         boundVar := ← reqNat j "boundVar", cycle := cyc }

def ThreadWriteSpec.toJson (w : ThreadWriteSpec) : Json :=
  Json.mkObj [("alloc", .num w.alloc), ("addrSpace", .num w.addrSpace), ("base", .num w.base),
    ("strideTid", .num w.strideTid), ("spanBytes", .num w.spanBytes),
    ("isWrite", .bool w.isWrite), ("epoch", .num w.epoch)]

def ThreadWriteSpec.ofJson? (j : Json) : Except String ThreadWriteSpec := do
  pure { alloc := ← reqNat j "alloc", addrSpace := ← optD j "addrSpace" 1 reqNat,
         base := ← optD j "base" 0 reqNat, strideTid := ← reqNat j "strideTid",
         spanBytes := ← reqNat j "spanBytes", isWrite := ← optD j "isWrite" true reqBool,
         epoch := ← optD j "epoch" 0 reqNat }

def BarrierEpochSpec.toJson (b : BarrierEpochSpec) : Json :=
  Json.mkObj [("epoch", .num b.epoch), ("memFlags", .num b.memFlags)]

def BarrierEpochSpec.ofJson? (j : Json) : Except String BarrierEpochSpec := do
  pure { epoch := ← reqNat j "epoch", memFlags := ← reqNat j "memFlags" }

def LoopDir.toJson : LoopDir → Json
  | .ascending => .str "ascending" | .descending => .str "descending"

def LoopDir.ofJson? : Json → Except String LoopDir
  | .str "ascending" => pure .ascending
  | .str "descending" => pure .descending
  | other => throw s!"expected LoopDir 'ascending' or 'descending', got {other}"

def LoopMeasureCert.toJson (c : LoopMeasureCert) : Json :=
  Json.mkObj [("loopName", .str c.loopName), ("dir", c.dir.toJson), ("initBound", .num c.initBound),
    ("stepDelta", .num c.stepDelta), ("exitBound", .num c.exitBound), ("bitWidth", .num c.bitWidth)]

def LoopMeasureCert.ofJson? (j : Json) : Except String LoopMeasureCert := do
  let dir ← match jFirst? j ["dir"] with | none => pure LoopDir.ascending | some v => LoopDir.ofJson? v
  pure { loopName := ← optD j "loopName" "" reqStr, dir, initBound := ← reqInt j "initBound",
         stepDelta := ← reqInt j "stepDelta", exitBound := ← reqInt j "exitBound",
         bitWidth := ← optD j "bitWidth" 64 reqNat }

def UniversalSafetyCert.toJson (cert : UniversalSafetyCert) : Json :=
  Json.mkObj [("kernel", .str cert.kernel), ("gridDim", .num cert.gridDim), ("maxIter", .num cert.maxIter),
    ("accesses", .arr (cert.accesses.map AffineAccess.toJson).toArray),
    ("diffBounds", .arr (cert.diffBounds.map DiffBoundOobCert.toJson).toArray),
    ("writes", .arr (cert.writes.map ThreadWriteSpec.toJson).toArray),
    ("barriers", .arr (cert.barriers.map BarrierEpochSpec.toJson).toArray),
    ("useEpochDrf", .bool cert.useEpochDrf),
    ("loops", .arr (cert.loops.map LoopMeasureCert.toJson).toArray)]

def UniversalSafetyCert.ofJson? (j : Json) : Except String UniversalSafetyCert := do
  pure { kernel := ← reqStr j "kernel", gridDim := ← reqNat j "gridDim",
         maxIter := ← optD j "maxIter" 1 reqNat,
         accesses := ← (← optD j "accesses" [] reqArr).mapM AffineAccess.ofJson?,
         diffBounds := ← (← optD j "diffBounds" [] reqArr).mapM DiffBoundOobCert.ofJson?,
         writes := ← (← optD j "writes" [] reqArr).mapM ThreadWriteSpec.ofJson?,
         barriers := ← (← optD j "barriers" [] reqArr).mapM BarrierEpochSpec.ofJson?,
         useEpochDrf := ← optD j "useEpochDrf" false reqBool,
         loops := ← (← optD j "loops" [] reqArr).mapM LoopMeasureCert.ofJson? }

structure UniversalSafetyReport where
  kernel            : String
  gridDim           : Nat
  maxIter           : Nat
  safe              : Bool
  oobProved         : Bool
  drfProved         : Bool
  terminationProved : Bool
  acyclicCfg        : Bool
  barrierLintLeads  : Nat
  accessCount       : Nat
  writeCount        : Nat
  loopCount         : Nat
  unresolvedReasons : List String
  cert              : Option UniversalSafetyCert
  deriving Repr, BEq

def UniversalSafetyReport.toJson (r : UniversalSafetyReport) : Json :=
  Json.mkObj [("kernel", .str r.kernel), ("gridDim", .num r.gridDim), ("maxIter", .num r.maxIter),
    ("safe", .bool r.safe), ("oobProved", .bool r.oobProved), ("drfProved", .bool r.drfProved),
    ("terminationProved", .bool r.terminationProved), ("acyclicCfg", .bool r.acyclicCfg),
    ("barrierLintLeads", .num r.barrierLintLeads), ("accessCount", .num r.accessCount),
    ("writeCount", .num r.writeCount), ("loopCount", .num r.loopCount),
    ("unresolvedReasons", jStrArr r.unresolvedReasons),
    ("cert", jOpt UniversalSafetyCert.toJson r.cert)]

def mkSafetyReport (kernel : String) (gridDim maxIter : Nat)
    (oobOk drfOk termOk acyclic : Bool) (lintCount : Nat)
    (unresolvedReasons : List String) (cert : UniversalSafetyCert) : UniversalSafetyReport :=
  let isSafe := oobOk && drfOk && termOk && checkUniversalSafetyB cert
  { kernel, gridDim, maxIter, safe := isSafe, oobProved := oobOk, drfProved := drfOk,
    terminationProved := termOk, acyclicCfg := acyclic, barrierLintLeads := lintCount,
    accessCount := cert.accesses.length, writeCount := cert.writes.length,
    loopCount := cert.loops.length, unresolvedReasons, cert := if isSafe then some cert else none }

def analyzeModuleUniversalSafety (m : IR.Module) (kernel : String) (gridDim : Nat)
    (bufSizes : List (Nat × Nat)) : UniversalSafetyReport :=
  let failReport (reason : String) : UniversalSafetyReport :=
    { kernel, gridDim, maxIter := 0, safe := false, oobProved := false, drfProved := false,
      terminationProved := false, acyclicCfg := false, barrierLintLeads := 0,
      accessCount := 0, writeCount := 0, loopCount := 0, unresolvedReasons := [reason], cert := none }
  match m.function? kernel with
  | none => failReport s!"kernel '{kernel}' not found in module"
  | some fn =>
    if fn.blocks.isEmpty then failReport s!"kernel '{kernel}' has no body (declaration)"
    else
      let acyclic := isAcyclicFuncB fn
      let loopOpt := extractFuncLoopMeasures fn
      let loops := loopOpt.getD []
      let termOk := loopOpt.isSome && loops.all checkLoopTerminatesB
      let maxIter := if loops.isEmpty then 1 else loops.foldl (fun acc l => max acc l.maxSteps) 1
      let (accesses, writes, barriers, unresolvedAccesses) := extractIrSafetySpecs m fn bufSizes maxIter
      let lintCount := (AIRLean.Verdict.BarrierLint.leads m kernel).length
      let singleTg : Bool := match m.kernels.find? (·.name == kernel) with
        | some { maxWorkGroupSize := some wg, .. } => decide (gridDim ≤ wg)
        | _ => false
      let directDrfOk := checkUniversalDrfB gridDim writes
      let useEpoch := !directDrfOk && singleTg && !barriers.isEmpty && (lintCount == 0) &&
        checkEpochDrfB gridDim writes barriers
      let cert : UniversalSafetyCert :=
        { kernel, gridDim, maxIter, accesses, diffBounds := [], writes, barriers,
          useEpochDrf := useEpoch, loops }
      let oobOk := unresolvedAccesses.isEmpty && checkAllAffineBoundsB gridDim maxIter accesses
      let drfOk := unresolvedAccesses.isEmpty && (directDrfOk || useEpoch)
      let allReasons := unresolvedAccesses ++
        (if termOk then [] else ["unresolved CFG cycle without certified ranking measure"]) ++
        (if oobOk || !unresolvedAccesses.isEmpty then [] else ["affine bounds check failed (potential OOB)"]) ++
        (if drfOk || !unresolvedAccesses.isEmpty then [] else ["DRF check failed (potential overlapping cross-thread access)"])
      mkSafetyReport kernel gridDim maxIter oobOk drfOk termOk acyclic lintCount allReasons cert

end AIRLean.Prove.UniversalSafety
