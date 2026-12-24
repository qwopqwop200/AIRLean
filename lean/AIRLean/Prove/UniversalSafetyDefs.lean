import Lean.Data.Json
import Std.Data.HashMap
import Std.Data.HashSet
import AIRLean.IR.Syntax
import AIRLean.IR.CFG
import AIRLean.Prove.SweepDisjoint
import AIRLean.Symb.DiffBound
import AIRLean.Overflow.ShiftAlignCheck
import AIRLean.Verdict.BarrierLint
import AIRLean.Check.Race

namespace AIRLean.Prove.UniversalSafety
open Lean (Json)
open AIRLean.IR
open AIRLean.Prove.SweepDisjoint
open AIRLean.Symb
open AIRLean.Overflow
open AIRLean.Verdict.BarrierLint
open AIRLean.Check.Race

/-- An affine memory access into buffer slot `bufSlot` of total byte size `bufBytes`.
At thread ID `tid` and loop iteration `it`, the access covers the half-open byte interval
`[byteStart tid it, byteEnd tid it)` where
* `byteStart tid it = base + tid * strideTid + it * strideIter + offset`,
* `byteEnd   tid it = byteStart tid it + elemBytes`. -/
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


/-- Starting byte offset accessed by thread `tid` at loop iteration `it`. -/
def AffineAccess.byteStart (acc : AffineAccess) (tid it : Nat) : Nat :=
  acc.base + tid * acc.strideTid + it * acc.strideIter + acc.offset


/-- Exclusive end byte offset accessed by thread `tid` at loop iteration `it`. -/
def AffineAccess.byteEnd (acc : AffineAccess) (tid it : Nat) : Nat :=
  acc.byteStart tid it + acc.elemBytes


/-- Decidable universal bounds check for an `AffineAccess` over all `tid < maxTid` and
all `it < maxIter`. Since every coefficient is non-negative (`Nat`), monotonicity attains the
exact maximum at `(maxTid - 1, maxIter - 1)`. -/
def checkAffineBoundsB (maxTid maxIter : Nat) (acc : AffineAccess) : Bool :=
  if maxTid == 0 || maxIter == 0 then true
  else decide (acc.byteEnd (maxTid - 1) (maxIter - 1) ≤ acc.bufBytes)


/-- Check universal bounds for every access in a list. -/
def checkAllAffineBoundsB (maxTid maxIter : Nat) (accs : List AffineAccess) : Bool :=
  accs.all (checkAffineBoundsB maxTid maxIter)


/-- Decidable universal alignment check reusing `Overflow.alignOkB`: if `base`, `strideTid`,
`strideIter`, and `offset` are all `alignBytes`-aligned (with `alignBytes > 0`), then every
thread and iteration accesses an `alignBytes`-aligned address. -/
def checkAffineAlignB (acc : AffineAccess) : Bool :=
  alignOkB acc.base acc.alignBytes &&
  alignOkB acc.strideTid acc.alignBytes &&
  alignOkB acc.strideIter acc.alignBytes &&
  alignOkB acc.offset acc.alignBytes


/-- Certified difference-bound (DBM) OOB-impossibility obligation reusing `Symb/DiffBound.lean`.
`guardCs` are the integer difference constraints implied by path guards and loop bounds;
`addrVar` represents the access end byte address and `boundVar` represents `bufBytes`.
Adding the negated safety edge `boundVar - addrVar ≤ -1` (i.e. `addrVar > boundVar`) and
checking a negative cycle `cycle` proves `env addrVar ≤ env boundVar` for EVERY valuation
`env : Nat → Int` satisfying `guardCs`. -/
structure DiffBoundOobCert where
  guardCs  : Array DiffConstraint
  addrVar  : Nat
  boundVar : Nat
  cycle    : DiffCycleCert
  deriving Repr, BEq, DecidableEq, Inhabited


/-- Constraint system combining `guardCs` with the negated bounds edge `boundVar - addrVar ≤ -1`. -/
def DiffBoundOobCert.allConstraints (c : DiffBoundOobCert) : Array DiffConstraint :=
  c.guardCs.push { lhs := c.boundVar, rhs := c.addrVar, bound := -1 }


/-- Decidable DBM OOB-impossibility checker delegating to `Symb.checkNegCycleB`. -/
def checkDiffBoundOobB (c : DiffBoundOobCert) : Bool :=
  checkNegCycleB c.allConstraints c.cycle


/-- Thread-parameterized memory access specification on allocation `alloc` in address space
`addrSpace` (1 = device, 3 = threadgroup). Thread `t` accesses the byte interval
`[base + t * strideTid, base + t * strideTid + spanBytes)` during barrier epoch `epoch`. -/
structure ThreadWriteSpec where
  alloc      : Nat
  addrSpace  : Nat := 1
  base       : Nat := 0
  strideTid  : Nat
  spanBytes  : Nat
  isWrite    : Bool := true
  epoch      : Nat := 0
  deriving Repr, BEq, DecidableEq, Inhabited


/-- Lower byte endpoint accessed by thread `t`. -/
def ThreadWriteSpec.byteLo (w : ThreadWriteSpec) (t : Nat) : Nat :=
  w.base + t * w.strideTid


/-- Exclusive upper byte endpoint accessed by thread `t`. -/
def ThreadWriteSpec.byteHi (w : ThreadWriteSpec) (t : Nat) : Nat :=
  w.base + t * w.strideTid + w.spanBytes


/-- Global exclusive upper byte endpoint across all threads `t < gridDim`. -/
def ThreadWriteSpec.globalHi (w : ThreadWriteSpec) (gridDim : Nat) : Nat :=
  if gridDim == 0 then w.base
  else w.base + (gridDim - 1) * w.strideTid + w.spanBytes


/-- Decidable pairwise parametric disjointness check for two `ThreadWriteSpec`s over `gridDim`:
holds if they target different allocations, are both reads, have non-overlapping global
intervals, or share a thread stride `S` with `w1.base + w1.spanBytes ≤ w2.base + S` and
`w2.base + w2.spanBytes ≤ w1.base + S` (which covers self-injectivity `spanBytes ≤ strideTid`,
same-element read+write, and multi-field AoS struct writes for arbitrarily large `gridDim`!). -/
def specsDisjointPairB (gridDim : Nat) (w1 w2 : ThreadWriteSpec) : Bool :=
  if gridDim ≤ 1 then true
  else if w1.alloc != w2.alloc then true
  else if !w1.isWrite && !w2.isWrite then true
  else
    decide (w1.globalHi gridDim ≤ w2.base) ||
    decide (w2.globalHi gridDim ≤ w1.base) ||
    (w1.strideTid == w2.strideTid &&
      decide (w1.base + w1.spanBytes ≤ w2.base + w1.strideTid) &&
      decide (w2.base + w2.spanBytes ≤ w1.base + w1.strideTid))


/-- O(W²) parametric affine DRF checker valid for ANY `gridDim` (including huge/unbounded grids). -/
def checkAffineDrfB (gridDim : Nat) (writes : List ThreadWriteSpec) : Bool :=
  writes.all fun w1 => writes.all fun w2 => specsDisjointPairB gridDim w1 w2


/-- Convert a `(ThreadWriteSpec, tid)` pair into a `SweepDisjoint.SpanItem`. -/
def ThreadWriteSpec.toSpanItem (w : ThreadWriteSpec) (t : Nat) : SpanItem :=
  { alloc := w.alloc, lo := w.byteLo t, hi := w.byteHi t, owner := t, isWrite := w.isWrite }


/-- Expand all `(w, t)` pairs for `w ∈ writes` and `t < gridDim` into concrete `SpanItem`s
for the O(N log N) sweep-line checker `SweepDisjoint.allDisjointSweep`. -/
def expandThreadSpans (gridDim : Nat) (writes : List ThreadWriteSpec) : List SpanItem :=
  writes.flatMap fun w => (List.range gridDim).map fun t => w.toSpanItem t


/-- Concrete O(N log N) sweep-line DRF checker reusing `SweepDisjoint.allDisjointSweep`. -/
def checkSweepDrfB (gridDim : Nat) (writes : List ThreadWriteSpec) : Bool :=
  allDisjointSweep (expandThreadSpans gridDim writes)


/-- Maximum concrete span expansion budget before skipping the concrete sweep fallback. -/
def sweepBudget : Nat := 4096


/-- **Unified Universal DRF Checker**: tries the O(W²) parametric affine checker first (instant
for arbitrary `gridDim`), falling back to the O(N log N) `SweepDisjoint.allDisjointSweep`
concrete sweep checker for irregular multi-stride specs within `sweepBudget`. -/
def checkUniversalDrfB (gridDim : Nat) (writes : List ThreadWriteSpec) : Bool :=
  checkAffineDrfB gridDim writes ||
  (decide (gridDim * writes.length ≤ sweepBudget) && checkSweepDrfB gridDim writes)


/-- A threadgroup barrier separating `epoch` from `epoch + 1`, annotated with Metal `mem_flags`
(bit 0 = `mem_device` for `addrSpace = 1`, bit 1 = `mem_threadgroup` for `addrSpace = 3`,
bit 2 = `mem_texture` for `addrSpace = 4`, checked via `Check.Race.flagsCover`). -/
structure BarrierEpochSpec where
  epoch    : Nat
  memFlags : Nat
  deriving Repr, BEq, DecidableEq, Inhabited


/-- Decidable check for `BarrierSeparated`. -/
def barrierSeparatedB (barriers : List BarrierEpochSpec) (w1 w2 : ThreadWriteSpec) : Bool :=
  (w1.addrSpace == w2.addrSpace) &&
  barriers.any fun b =>
    (decide (w1.epoch ≤ b.epoch ∧ b.epoch < w2.epoch) ||
     decide (w2.epoch ≤ b.epoch ∧ b.epoch < w1.epoch)) &&
    flagsCover b.memFlags w1.addrSpace


/-- Decidable barrier-epoch DRF checker over a threadgroup of `tgSize` threads. -/
def checkEpochDrfB (tgSize : Nat) (writes : List ThreadWriteSpec)
    (barriers : List BarrierEpochSpec) : Bool :=
  writes.all fun w1 => writes.all fun w2 =>
    specsDisjointPairB tgSize w1 w2 || barrierSeparatedB barriers w1 w2


/-- Direction of a monotonic loop induction variable. -/
inductive LoopDir where
  | ascending   -- counter starts ≥ initBound, advances by ≥ stepDelta, exits when c ≥ exitBound
  | descending  -- counter starts ≤ initBound, decreases by ≥ stepDelta, exits when c ≤ exitBound
  deriving Repr, BEq, DecidableEq, Inhabited


/-- Ranking-measure termination certificate for a single loop.
When `bitWidth = 32` and `dir = .ascending`, `checkLoopTerminatesB` also checks that the
signed 32-bit increment `c + stepDelta` cannot wrap past `INT32_MAX = 2^31 - 1` using
`Overflow.loopCounterCanWrap32B`. -/
structure LoopMeasureCert where
  loopName  : String := ""
  dir       : LoopDir := .ascending
  initBound : Int
  stepDelta : Int
  exitBound : Int
  bitWidth  : Nat := 64
  deriving Repr, BEq, DecidableEq, Inhabited


/-- **Well-founded ranking measure `rank : Int → Nat`** measuring remaining distance to exit. -/
def LoopMeasureCert.rank (cert : LoopMeasureCert) (c : Int) : Nat :=
  match cert.dir with
  | .ascending => if c < cert.exitBound then (cert.exitBound - c).toNat else 0
  | .descending => if cert.exitBound < c then (c - cert.exitBound).toNat else 0


/-- Tight upper bound `⌈span / stepDelta⌉` on iterations from any `validInit` state. -/
def LoopMeasureCert.maxSteps (cert : LoopMeasureCert) : Nat :=
  if cert.stepDelta ≤ 0 then 0
  else
    let span : Nat := match cert.dir with
      | .ascending => if cert.initBound < cert.exitBound then (cert.exitBound - cert.initBound).toNat else 0
      | .descending => if cert.exitBound < cert.initBound then (cert.initBound - cert.exitBound).toNat else 0
    (span + cert.stepDelta.toNat - 1) / cert.stepDelta.toNat


/-- Tight upper bound on iterations starting from an arbitrary initial counter `c0 : Int`. -/
def LoopMeasureCert.stepsFrom (cert : LoopMeasureCert) (c0 : Int) : Nat :=
  if cert.stepDelta ≤ 0 then 0
  else (cert.rank c0 + cert.stepDelta.toNat - 1) / cert.stepDelta.toNat


/-- Decidable loop termination checker: verifies strictly positive `stepDelta ≥ 1`, positive
`bitWidth`, and (for 32-bit ascending loops with positive bound) no signed i32 wrap via
`Overflow.loopCounterCanWrap32B`. -/
def checkLoopTerminatesB (cert : LoopMeasureCert) : Bool :=
  decide (0 < cert.stepDelta ∧ 0 < cert.bitWidth) &&
  (if cert.bitWidth == 32 && cert.dir == .ascending && decide (0 < cert.exitBound) then
     !loopCounterCanWrap32B cert.exitBound cert.stepDelta
   else true)


/-- Decidable verifier that `topo : Array Nat` is a valid strict topological ranking of `g`:
`topo.size = g.size`, every `u < g.size` has `topo[u]! < g.size`, and every edge `u → v`
strictly increases rank (`topo[u]! < topo[v]!`). -/
def checkTopoOrderB (g : CFG.Graph) (topo : Array Nat) : Bool :=
  (topo.size == g.size) &&
  CFG.allBelow g.size fun u =>
    decide (topo[u]! < g.size) &&
    (g[u]!).toList.all fun v => decide (v < g.size ∧ topo[u]! < topo[v]!)


/-- Total Kahn topological sort (zero `partial def`): returns a candidate `topo : Array Nat`
mapping each block index `u` to its topological rank `0 .. g.size - 1`, or `none` if a cycle
is detected. Always verified by `checkTopoOrderB` before trusting. -/
def computeTopoOrder? (g : CFG.Graph) : Option (Array Nat) := Id.run do
  let n := g.size
  let mut indeg : Array Nat := Array.replicate n 0
  for u in [0:n] do
    for v in g[u]! do
      if v < n then
        indeg := indeg.modify v (· + 1)
  let mut queue : Array Nat := #[]
  for u in [0:n] do
    if indeg[u]! == 0 then
      queue := queue.push u
  let mut head : Nat := 0
  let mut topo : Array Nat := Array.replicate n n
  let mut assigned : Nat := 0
  for _ in [0:n] do
    if head < queue.size then
      let u := queue[head]!
      head := head + 1
      topo := topo.set! u assigned
      assigned := assigned + 1
      for v in g[u]! do
        if v < n then
          let d := indeg[v]! - 1
          indeg := indeg.set! v d
          if d == 0 then
            queue := queue.push v
  if assigned == n then return some topo
  else return none


/-- Decidable check whether CFG `g` is acyclic, verified via `checkTopoOrderB`. -/
def isAcyclicCfgB (g : CFG.Graph) : Bool :=
  match computeTopoOrder? g with
  | some topo => checkTopoOrderB g topo
  | none => false


/-- Decidable check whether an AIR `IR.Function` has an acyclic CFG of size `fn.blocks.size`. -/
def isAcyclicFuncB (fn : IR.Function) : Bool :=
  match CFG.graph fn with
  | some g => (g.size == fn.blocks.size) && isAcyclicCfgB g
  | none => false


/-- Whether block `dst` is reachable from block `src` in CFG `g` (total bounded DFS). -/
private def cfgReachable (g : CFG.Graph) (src dst : Nat) : Bool := Id.run do
  let n := g.size
  if src ≥ n || dst ≥ n then return false
  let mut seen := Array.replicate n false
  let mut todo := #[src]
  let mut fuel := n + g.foldl (fun a ss => a + ss.size) 0 + 2
  while h : todo.size > 0 do
    if fuel = 0 then break
    fuel := fuel - 1
    let x := todo[todo.size - 1]
    todo := todo.pop
    if x == dst then return true
    if x ≥ n || seen[x]! then continue
    seen := seen.set! x true
    todo := todo ++ g[x]!
  return false


/-- Remove a list of directed edges `(u, v)` from CFG `g`. -/
private def removeCfgEdges (g : CFG.Graph) (edges : List (Nat × Nat)) : CFG.Graph :=
  (Array.range g.size).map fun u =>
    g[u]!.filter fun v => !edges.contains (u, v)


/-- Collect candidate back-edges `(latch, header)` where `latch` is reachable from `header`
and `header ≤ latch` (standard reverse-postorder / textual loop back-edge order). -/
private def findBackEdges (g : CFG.Graph) : List (Nat × Nat) := Id.run do
  let n := g.size
  let mut out : List (Nat × Nat) := []
  for u in [0:n] do
    for v in g[u]! do
      if v < n && v ≤ u && cfgReachable g v u then
        if !out.contains (u, v) then
          out := out ++ [(u, v)]
  return out


/-- Map SSA local names to their defining instruction in `fn`. -/
private def buildDefMap (fn : IR.Function) : Std.HashMap String Instr := Id.run do
  let mut m : Std.HashMap String Instr := {}
  for blk in fn.blocks do
    for ins in blk.instrs do
      if let some r := ins.res then
        m := m.insert r ins
  return m


/-- Bit width of an integer `Ty`. -/
private def intTyWidth? : Ty → Option Nat
  | .int w => some w
  | _ => none


/-- Attempt to recognize a step update `%next = add/sub %iv, const` (returning `(dir, delta)`
with `delta > 0`). -/
private def matchStepInstr? (defs : Std.HashMap String Instr) (ivName nextName : String) :
    Option (LoopDir × Int) :=
  match defs.get? nextName with
  | none => none
  | some ins =>
    match ins.op with
    | .bin .add (.local n _) (.int _ c) | .bin .add (.int _ c) (.local n _) =>
      if n == ivName then
        if c > 0 then some (.ascending, c)
        else if c < 0 then some (.descending, -c)
        else none
      else none
    | .bin .sub (.local n _) (.int _ c) =>
      if n == ivName then
        if c > 0 then some (.descending, c)
        else if c < 0 then some (.ascending, -c)
        else none
      else none
    | _ => none


/-- Match an exit guard `condbr %cond, tLbl, fLbl` in `blk` where `%cond = icmp pred lhs rhs`
tests `ivName` or `nextName` against a constant bound `exitBound`, and branching to `stayLbl`
(a block inside the loop) enforces termination in direction `dir`. -/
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
        -- Normalize comparison to `(ivSide, cmpPred, boundVal)` where `cmpPred` holds when STAYING in loop.
        let flipPred : ICmp → ICmp
          | .eq => .eq | .ne => .ne
          | .ult => .ugt | .ule => .uge | .ugt => .ult | .uge => .ule
          | .slt => .sgt | .sle => .sge | .sgt => .slt | .sge => .sle
        let negPred : ICmp → ICmp
          | .eq => .ne | .ne => .eq
          | .ult => .uge | .ule => .ugt | .ugt => .ule | .uge => .ult
          | .slt => .sge | .sle => .sgt | .sgt => .sle | .sge => .slt
        let raw? : Option (ICmp × Int) :=
          match a, b with
          | .local n _, .int _ c =>
            if n == ivName || n == nextName then some (pred, c) else none
          | .int _ c, .local n _ =>
            if n == ivName || n == nextName then some (flipPred pred, c) else none
          | _, _ => none
        match raw? with
        | none => none
        | some (p0, bound) =>
          let stayPred := if stayOnTrue then p0 else negPred p0
          match dir, stayPred with
          | .ascending, .ult | .ascending, .slt => some bound
          | .ascending, .ule | .ascending, .sle => some (bound + 1)
          | .ascending, .ne => if stepDelta == 1 then some bound else none
          | .descending, .ugt | .descending, .sgt => some bound
          | .descending, .uge | .descending, .sge => some (bound - 1)
          | .descending, .ne => if stepDelta == 1 then some bound else none
          | _, _ => none
    | _ => none
  | _ => none


/-- Extract a verified `LoopMeasureCert` for back-edge `(latchIdx, headerIdx)` in `fn`, if one
exists. Requires a `phi` induction variable in `headerIdx`, a constant positive-step update
along the back-edge from `latchIdx`, a constant loop-invariant exit bound in `headerIdx` or
`latchIdx`, and `checkLoopTerminatesB cert = true`. -/
private def extractBackEdgeMeasure? (fn : IR.Function) (g : CFG.Graph)
    (defs : Std.HashMap String Instr) (latchIdx headerIdx : Nat) : Option LoopMeasureCert := Id.run do
  let some headerBlk := fn.blocks[headerIdx]? | return none
  let some latchBlk := fn.blocks[latchIdx]? | return none
  -- Blocks belonging to this loop (reachable from header and can reach latch)
  let mut loopLbls : List String := []
  for i in [0:fn.blocks.size] do
    if cfgReachable g headerIdx i && cfgReachable g i latchIdx then
      loopLbls := fn.blocks[i]!.label :: loopLbls
  for ins in headerBlk.instrs do
    let some ivName := ins.res | continue
    let some bw := intTyWidth? ins.ty | continue
    let .phi incoming := ins.op | continue
    -- Find back-edge incoming value from latch and preheader initial value
    let mut backVal? : Option String := none
    let mut initVal? : Option Int := none
    for (v, lbl) in incoming do
      if lbl == latchBlk.label then
        if let .local nextName _ := v then
          backVal? := some nextName
      else
        if let .int _ c := v then
          initVal? := some c
    let some nextName := backVal? | continue
    let some (dir, delta) := matchStepInstr? defs ivName nextName | continue
    let bound? :=
      match matchExitBound? defs headerBlk ivName nextName dir delta loopLbls with
      | some b => some b
      | none => matchExitBound? defs latchBlk ivName nextName dir delta loopLbls
    let some exitBound := bound? | continue
    let some initBound := initVal? | continue
    -- For `ne` guards with step 1, verify counter does not start past exitBound
    let initConsistent := match dir with
      | .ascending => decide (initBound ≤ exitBound)
      | .descending => decide (exitBound ≤ initBound)
    if !initConsistent then continue
    let cert : LoopMeasureCert :=
      { loopName := s!"{fn.name}:{headerBlk.label}<-{latchBlk.label}"
        dir := dir
        initBound := initBound
        stepDelta := delta
        exitBound := exitBound
        bitWidth := bw }
    if checkLoopTerminatesB cert then
      return some cert
  return none


/-- Extract verified loop termination measures for every back-edge of `fn`.
Returns `some []` when `fn` is acyclic, `some certs` when removing all certified back-edges
yields a verified acyclic CFG (`isAcyclicCfgB`), or `none` if any CFG cycle lacks a certified
decreasing ranking measure. -/
def extractFuncLoopMeasures (fn : IR.Function) : Option (List LoopMeasureCert) := do
  let g ← CFG.graph fn
  if g.size != fn.blocks.size then none
  else if isAcyclicCfgB g then some []
  else
    let backEdges := findBackEdges g
    if backEdges.isEmpty then none
    else
      let gCut := removeCfgEdges g backEdges
      if !isAcyclicCfgB gCut then none
      else
        let defs := buildDefMap fn
        let certs? := backEdges.mapM fun (latch, header) =>
          extractBackEdgeMeasure? fn g defs latch header
        certs?


/-- **IR CFG Loop-Measure Termination Checker**: returns `true` iff `fn` has either a verified
acyclic CFG OR every cycle-breaking back-edge has a certified decreasing `LoopMeasureCert`
passing `checkLoopTerminatesB`. -/
def checkFuncLoopMeasuresB (fn : IR.Function) : Bool :=
  match extractFuncLoopMeasures fn with
  | some certs => certs.all checkLoopTerminatesB
  | none => false


/-- Exact byte size of simple AIR scalar/vector/array types (total with recursion fuel). -/
def tyByteSizeAux (m : IR.Module) : Nat → Ty → Option Nat
  | 0, _ => none
  | fuel + 1, t =>
    match t with
    | .int bits => if bits == 0 then none else some ((bits + 7) / 8)
    | .float fk => some (fk.bits / 8)
    | .ptr _ _ => some 8
    | .vec n elem => do
      let eb ← tyByteSizeAux m fuel elem
      some (n * eb)
    | .arr n elem => do
      let eb ← tyByteSizeAux m fuel elem
      some (n * eb)
    | .struct fields _ => do
      let sizes ← fields.mapM (tyByteSizeAux m fuel)
      some (sizes.foldl (· + ·) 0)
    | .named name =>
      match m.types.lookup name with
      | some resolved => tyByteSizeAux m fuel resolved
      | none => none
    | _ => none


/-- Byte size of an AIR type `t` in module `m`. -/
def tyByteSize? (m : IR.Module) (t : Ty) : Option Nat :=
  tyByteSizeAux m 16 t


/-- Symbolic affine integer expression `const + tidCoeff * tid + iterCoeff * it`. -/
private structure SymAff where
  const     : Nat := 0
  tidCoeff  : Nat := 0
  iterCoeff : Nat := 0
  deriving Repr, BEq, Inhabited


private def SymAff.add (a b : SymAff) : SymAff :=
  { const := a.const + b.const
    tidCoeff := a.tidCoeff + b.tidCoeff
    iterCoeff := a.iterCoeff + b.iterCoeff }


private def SymAff.scale (k : Nat) (a : SymAff) : SymAff :=
  { const := k * a.const
    tidCoeff := k * a.tidCoeff
    iterCoeff := k * a.iterCoeff }


/-- Symbolic pointer expression pointing into buffer slot `bufSlot` of `bufBytes` bytes. -/
private structure SymPtr where
  bufSlot   : Nat
  addrSpace : Nat
  bufBytes  : Nat
  byteOff   : SymAff
  deriving Repr, BEq, Inhabited


private def evalSymAff (env : Std.HashMap String SymAff) : Value → Option SymAff
  | .int _ c => if c ≥ 0 then some { const := c.toNat } else none
  | .local n _ => env.get? n
  | _ => none


private def evalSymPtr (penv : Std.HashMap String SymPtr) : Value → Option SymPtr
  | .local n _ => penv.get? n
  | _ => none


/-- Conservative IR-level extractor scanning all loads, stores, atomics, and barriers in `fn`.
Returns `(accesses, writeSpecs, barriers, unresolvedReasons)`.
Any memory instruction whose pointer cannot be resolved to an exact non-negative affine expression
on a known-size buffer is recorded in `unresolvedReasons` (preserving Zero-FP soundness). -/
def extractIrSafetySpecs (m : IR.Module) (fn : IR.Function)
    (bufSizes : List (Nat × Nat)) (maxIter : Nat) :
    List AffineAccess × List ThreadWriteSpec × List BarrierEpochSpec × List String := Id.run do
  let mut affEnv : Std.HashMap String SymAff := {}
  let mut ptrEnv : Std.HashMap String SymPtr := {}
  let mut tidVecNames : Std.HashSet String := {}
  let params := fn.params.toArray
  -- Seed parameters from kernel metadata when available, otherwise positional buffer params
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
        let sz? := match bufSizes.lookup slot with
          | some s => some s
          | none => ka.bufferSize
        if let some sz := sz? then
          ptrEnv := ptrEnv.insert p.name { bufSlot := slot, addrSpace := as, bufBytes := sz, byteOff := {} }
      | _ => pure ()
  | none =>
    -- Fallback for standalone IR functions without `!air.kernel` metadata:
    -- `.ptr` params map to buffer slots 0, 1, ... and the first `.int` param named `tid`/`gid` is tid.
    let mut slot : Nat := 0
    for p in fn.params do
      match p.ty with
      | .ptr _ as =>
        if let some sz := bufSizes.lookup slot then
          ptrEnv := ptrEnv.insert p.name { bufSlot := slot, addrSpace := as, bufBytes := sz, byteOff := {} }
        slot := slot + 1
      | .int _ =>
        if p.name == "tid" || p.name == "gid" || p.name.startsWith "tid" then
          affEnv := affEnv.insert p.name { tidCoeff := 1 }
      | .vec _ (.int _) =>
        if p.name == "tid" || p.name == "gid" || p.name.startsWith "tid" then
          tidVecNames := tidVecNames.insert p.name
      | _ => pure ()

  -- Seed simple induction-variable phis (`iterCoeff := 1`) with 0 initial value and +1 step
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

  for blk in fn.blocks do
    for ins in blk.instrs do
      match ins.op with
      | .extractelement (.local v _) (.int _ 0) =>
        if tidVecNames.contains v then
          if let some r := ins.res then
            affEnv := affEnv.insert r { tidCoeff := 1 }
      | .cast .zext v _ | .cast .sext v _ | .cast .trunc v _ =>
        if let some r := ins.res then
          if let some a := evalSymAff affEnv v then
            affEnv := affEnv.insert r a
      | .cast .bitcast v _ | .cast .addrspacecast v _ =>
        if let some r := ins.res then
          if let some p := evalSymPtr ptrEnv v then
            ptrEnv := ptrEnv.insert r p
      | .bin .add a b =>
        if let some r := ins.res then
          if let (some ea, some eb) := (evalSymAff affEnv a, evalSymAff affEnv b) then
            affEnv := affEnv.insert r (ea.add eb)
      | .bin .mul a b =>
        if let some r := ins.res then
          match evalSymAff affEnv a, evalSymAff affEnv b with
          | some ea, some eb =>
            if ea.tidCoeff == 0 && ea.iterCoeff == 0 then
              affEnv := affEnv.insert r (eb.scale ea.const)
            else if eb.tidCoeff == 0 && eb.iterCoeff == 0 then
              affEnv := affEnv.insert r (ea.scale eb.const)
          | _, _ => pure ()
      | .bin .shl a (.int _ sh) =>
        if let some r := ins.res then
          if sh ≥ 0 && sh < 32 then
            if let some ea := evalSymAff affEnv a then
              affEnv := affEnv.insert r (ea.scale (2 ^ sh.toNat))
      | .gep srcTy base idxs =>
        if let some r := ins.res then
          if let some p := evalSymPtr ptrEnv base then
            match idxs with
            | [idxVal] =>
              if let (some eb, some idxAff) := (tyByteSize? m srcTy, evalSymAff affEnv idxVal) then
                ptrEnv := ptrEnv.insert r { p with byteOff := p.byteOff.add (idxAff.scale eb) }
            | [.int _ 0, idxVal] =>
              match m.resolve srcTy with
              | .arr _ elemTy | .vec _ elemTy =>
                if let (some eb, some idxAff) := (tyByteSize? m elemTy, evalSymAff affEnv idxVal) then
                  ptrEnv := ptrEnv.insert r { p with byteOff := p.byteOff.add (idxAff.scale eb) }
              | _ => pure ()
            | _ => pure ()
      | .load ty ptr align =>
        match evalSymPtr ptrEnv ptr, tyByteSize? m ty with
        | some p, some eb =>
          let acc : AffineAccess :=
            { bufSlot := p.bufSlot
              base := p.byteOff.const
              strideTid := p.byteOff.tidCoeff
              strideIter := p.byteOff.iterCoeff
              offset := 0
              elemBytes := eb
              bufBytes := p.bufBytes
              isWrite := false
              alignBytes := align.getD 1 }
          accesses := accesses ++ [acc]
          let span := if maxIter == 0 then 0 else (maxIter - 1) * p.byteOff.iterCoeff + eb
          writes := writes ++ [{
            alloc := p.bufSlot
            addrSpace := p.addrSpace
            base := p.byteOff.const
            strideTid := p.byteOff.tidCoeff
            spanBytes := span
            isWrite := false
            epoch := curEpoch }]
        | _, _ =>
          unresolved := unresolved ++ [s!"line {ins.line}: unresolved load address or type size"]
      | .store v ptr align =>
        let vTy : Ty := match v with
          | .local _ t | .global _ t | .int t _ | .float t _ | .null t
          | .undef t | .poison t | .zero t | .agg t _ | .cexpr t _ => t
          | .md _ => .void
        match evalSymPtr ptrEnv ptr, tyByteSize? m vTy with
        | some p, some eb =>
          let acc : AffineAccess :=
            { bufSlot := p.bufSlot
              base := p.byteOff.const
              strideTid := p.byteOff.tidCoeff
              strideIter := p.byteOff.iterCoeff
              offset := 0
              elemBytes := eb
              bufBytes := p.bufBytes
              isWrite := true
              alignBytes := align.getD 1 }
          accesses := accesses ++ [acc]
          let span := if maxIter == 0 then 0 else (maxIter - 1) * p.byteOff.iterCoeff + eb
          writes := writes ++ [{
            alloc := p.bufSlot
            addrSpace := p.addrSpace
            base := p.byteOff.const
            strideTid := p.byteOff.tidCoeff
            spanBytes := span
            isWrite := true
            epoch := curEpoch }]
        | _, _ =>
          unresolved := unresolved ++ [s!"line {ins.line}: unresolved store address or value type size"]
      | .atomicrmw _ _ _ _ | .cmpxchg _ _ _ _ _ _ =>
        unresolved := unresolved ++ [s!"line {ins.line}: atomic memory operation requires atomic race proof"]
      | .call callee _ args _ =>
        if isBarrierName callee then
          let fl : Nat := match args with
            | .int _ c :: _ => if c ≥ 0 then c.toNat else 0
            | _ => 3
          barriers := barriers ++ [{ epoch := curEpoch, memFlags := fl }]
          curEpoch := curEpoch + 1
      | _ => pure ()
  return (accesses, writes, barriers, unresolved)


/-- Complete all-input, all-thread Universal Safety Certificate bundling bounds obligations,
DRF obligations, and loop ranking-measure termination obligations. -/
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


/-- **Combined decidable Universal Safety Checker**. -/
def checkUniversalSafetyB (cert : UniversalSafetyCert) : Bool :=
  checkAllAffineBoundsB cert.gridDim cert.maxIter cert.accesses &&
  cert.diffBounds.all checkDiffBoundOobB &&
  (if cert.useEpochDrf then
     checkEpochDrfB cert.gridDim cert.writes cert.barriers
   else
     checkUniversalDrfB cert.gridDim cert.writes) &&
  cert.loops.all checkLoopTerminatesB


private def jGetField (j : Json) (k : String) : Except String Json :=
  j.getObjVal? k


private def jGetNat (j : Json) (k : String) : Except String Nat := do
  let v ← jGetField j k
  v.getNat?


private def jGetNatD (j : Json) (k : String) (d : Nat) : Except String Nat :=
  match j.getObjVal? k with
  | .error _ => pure d
  | .ok .null => pure d
  | .ok v => v.getNat?


private def jGetInt (j : Json) (k : String) : Except String Int := do
  let v ← jGetField j k
  v.getInt?


private def jGetStr (j : Json) (k : String) : Except String String := do
  let v ← jGetField j k
  v.getStr?


private def jGetStrD (j : Json) (k : String) (d : String) : Except String String :=
  match j.getObjVal? k with
  | .error _ => pure d
  | .ok .null => pure d
  | .ok v => v.getStr?


private def jGetBoolD (j : Json) (k : String) (d : Bool) : Except String Bool :=
  match j.getObjVal? k with
  | .error _ => pure d
  | .ok .null => pure d
  | .ok v => v.getBool?


private def jGetArrD (j : Json) (k : String) : Except String (Array Json) :=
  match j.getObjVal? k with
  | .error _ => pure #[]
  | .ok .null => pure #[]
  | .ok v => v.getArr?


def AffineAccess.toJson (a : AffineAccess) : Json :=
  Json.mkObj
    [ ("bufSlot", .num a.bufSlot)
    , ("base", .num a.base)
    , ("strideTid", .num a.strideTid)
    , ("strideIter", .num a.strideIter)
    , ("offset", .num a.offset)
    , ("elemBytes", .num a.elemBytes)
    , ("bufBytes", .num a.bufBytes)
    , ("isWrite", .bool a.isWrite)
    , ("alignBytes", .num a.alignBytes) ]


def AffineAccess.ofJson? (j : Json) : Except String AffineAccess := do
  pure
    { bufSlot := ← jGetNatD j "bufSlot" 0
      base := ← jGetNatD j "base" 0
      strideTid := ← jGetNat j "strideTid"
      strideIter := ← jGetNatD j "strideIter" 0
      offset := ← jGetNatD j "offset" 0
      elemBytes := ← jGetNat j "elemBytes"
      bufBytes := ← jGetNat j "bufBytes"
      isWrite := ← jGetBoolD j "isWrite" false
      alignBytes := ← jGetNatD j "alignBytes" 1 }


def DiffConstraint.toJson (c : DiffConstraint) : Json :=
  Json.mkObj [("lhs", .num c.lhs), ("rhs", .num c.rhs), ("bound", .num c.bound)]


def DiffConstraint.ofJson? (j : Json) : Except String DiffConstraint := do
  pure { lhs := ← jGetNat j "lhs", rhs := ← jGetNat j "rhs", bound := ← jGetInt j "bound" }


def DiffBoundOobCert.toJson (c : DiffBoundOobCert) : Json :=
  Json.mkObj
    [ ("guardCs", .arr (c.guardCs.map DiffConstraint.toJson))
    , ("addrVar", .num c.addrVar)
    , ("boundVar", .num c.boundVar)
    , ("cycle", .arr (c.cycle.map fun (i : Nat) => Json.num i).toArray) ]


def DiffBoundOobCert.ofJson? (j : Json) : Except String DiffBoundOobCert := do
  let gArr ← jGetArrD j "guardCs"
  let gs ← gArr.mapM DiffConstraint.ofJson?
  let cycArr ← jGetArrD j "cycle"
  let cyc ← cycArr.toList.mapM Json.getNat?
  pure
    { guardCs := gs
      addrVar := ← jGetNat j "addrVar"
      boundVar := ← jGetNat j "boundVar"
      cycle := cyc }


def ThreadWriteSpec.toJson (w : ThreadWriteSpec) : Json :=
  Json.mkObj
    [ ("alloc", .num w.alloc)
    , ("addrSpace", .num w.addrSpace)
    , ("base", .num w.base)
    , ("strideTid", .num w.strideTid)
    , ("spanBytes", .num w.spanBytes)
    , ("isWrite", .bool w.isWrite)
    , ("epoch", .num w.epoch) ]


def ThreadWriteSpec.ofJson? (j : Json) : Except String ThreadWriteSpec := do
  pure
    { alloc := ← jGetNat j "alloc"
      addrSpace := ← jGetNatD j "addrSpace" 1
      base := ← jGetNatD j "base" 0
      strideTid := ← jGetNat j "strideTid"
      spanBytes := ← jGetNat j "spanBytes"
      isWrite := ← jGetBoolD j "isWrite" true
      epoch := ← jGetNatD j "epoch" 0 }


def BarrierEpochSpec.toJson (b : BarrierEpochSpec) : Json :=
  Json.mkObj [("epoch", .num b.epoch), ("memFlags", .num b.memFlags)]


def BarrierEpochSpec.ofJson? (j : Json) : Except String BarrierEpochSpec := do
  pure { epoch := ← jGetNat j "epoch", memFlags := ← jGetNat j "memFlags" }


def LoopDir.toJson : LoopDir → Json
  | .ascending => .str "ascending"
  | .descending => .str "descending"


def LoopDir.ofJson? : Json → Except String LoopDir
  | .str "ascending" => pure .ascending
  | .str "descending" => pure .descending
  | other => throw s!"expected LoopDir 'ascending' or 'descending', got {other}"


def LoopMeasureCert.toJson (c : LoopMeasureCert) : Json :=
  Json.mkObj
    [ ("loopName", .str c.loopName)
    , ("dir", c.dir.toJson)
    , ("initBound", .num c.initBound)
    , ("stepDelta", .num c.stepDelta)
    , ("exitBound", .num c.exitBound)
    , ("bitWidth", .num c.bitWidth) ]


def LoopMeasureCert.ofJson? (j : Json) : Except String LoopMeasureCert := do
  let dir ← match j.getObjVal? "dir" with
    | .error _ => pure LoopDir.ascending
    | .ok .null => pure LoopDir.ascending
    | .ok v => LoopDir.ofJson? v
  pure
    { loopName := ← jGetStrD j "loopName" ""
      dir := dir
      initBound := ← jGetInt j "initBound"
      stepDelta := ← jGetInt j "stepDelta"
      exitBound := ← jGetInt j "exitBound"
      bitWidth := ← jGetNatD j "bitWidth" 64 }


def UniversalSafetyCert.toJson (cert : UniversalSafetyCert) : Json :=
  Json.mkObj
    [ ("kernel", .str cert.kernel)
    , ("gridDim", .num cert.gridDim)
    , ("maxIter", .num cert.maxIter)
    , ("accesses", .arr (cert.accesses.map AffineAccess.toJson).toArray)
    , ("diffBounds", .arr (cert.diffBounds.map DiffBoundOobCert.toJson).toArray)
    , ("writes", .arr (cert.writes.map ThreadWriteSpec.toJson).toArray)
    , ("barriers", .arr (cert.barriers.map BarrierEpochSpec.toJson).toArray)
    , ("useEpochDrf", .bool cert.useEpochDrf)
    , ("loops", .arr (cert.loops.map LoopMeasureCert.toJson).toArray) ]


def UniversalSafetyCert.ofJson? (j : Json) : Except String UniversalSafetyCert := do
  let accArr ← jGetArrD j "accesses"
  let accs ← accArr.toList.mapM AffineAccess.ofJson?
  let dbArr ← jGetArrD j "diffBounds"
  let dbs ← dbArr.toList.mapM DiffBoundOobCert.ofJson?
  let wrArr ← jGetArrD j "writes"
  let wrs ← wrArr.toList.mapM ThreadWriteSpec.ofJson?
  let barArr ← jGetArrD j "barriers"
  let bars ← barArr.toList.mapM BarrierEpochSpec.ofJson?
  let lpArr ← jGetArrD j "loops"
  let lps ← lpArr.toList.mapM LoopMeasureCert.ofJson?
  pure
    { kernel := ← jGetStr j "kernel"
      gridDim := ← jGetNat j "gridDim"
      maxIter := ← jGetNatD j "maxIter" 1
      accesses := accs
      diffBounds := dbs
      writes := wrs
      barriers := bars
      useEpochDrf := ← jGetBoolD j "useEpochDrf" false
      loops := lps }


/-- JSON-ready summary report produced by `analyzeModuleUniversalSafety` for `proveCheck --safety-all`. -/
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
  Json.mkObj
    [ ("kernel", .str r.kernel)
    , ("gridDim", .num r.gridDim)
    , ("maxIter", .num r.maxIter)
    , ("safe", .bool r.safe)
    , ("oobProved", .bool r.oobProved)
    , ("drfProved", .bool r.drfProved)
    , ("terminationProved", .bool r.terminationProved)
    , ("acyclicCfg", .bool r.acyclicCfg)
    , ("barrierLintLeads", .num r.barrierLintLeads)
    , ("accessCount", .num r.accessCount)
    , ("writeCount", .num r.writeCount)
    , ("loopCount", .num r.loopCount)
    , ("unresolvedReasons", .arr (r.unresolvedReasons.map Json.str).toArray)
    , ("cert", match r.cert with | some c => c.toJson | none => .null) ]


/-- Build a `UniversalSafetyReport` from a pre-validated certificate and pillar flags. -/
def mkSafetyReport (kernel : String) (gridDim maxIter : Nat)
    (oobOk drfOk termOk acyclic : Bool) (lintCount : Nat)
    (unresolvedReasons : List String) (cert : UniversalSafetyCert) :
    UniversalSafetyReport :=
  let isSafe := oobOk && drfOk && termOk && checkUniversalSafetyB cert
  { kernel := kernel
    gridDim := gridDim
    maxIter := maxIter
    safe := isSafe
    oobProved := oobOk
    drfProved := drfOk
    terminationProved := termOk
    acyclicCfg := acyclic
    barrierLintLeads := lintCount
    accessCount := cert.accesses.length
    writeCount := cert.writes.length
    loopCount := cert.loops.length
    unresolvedReasons := unresolvedReasons
    cert := if isSafe then some cert else none }


/-- Analyze a compiled AIR `IR.Module` kernel for all-input, all-thread universal safety
(OOB-freedom + DRF + Termination). Every `safe = true` verdict is backed by an explicit
`UniversalSafetyCert` verified by `checkUniversalSafetyB`. -/
def analyzeModuleUniversalSafety (m : IR.Module) (kernel : String) (gridDim : Nat)
    (bufSizes : List (Nat × Nat)) : UniversalSafetyReport :=
  match m.function? kernel with
  | none =>
    { kernel := kernel
      gridDim := gridDim
      maxIter := 0
      safe := false
      oobProved := false
      drfProved := false
      terminationProved := false
      acyclicCfg := false
      barrierLintLeads := 0
      accessCount := 0
      writeCount := 0
      loopCount := 0
      unresolvedReasons := [s!"kernel '{kernel}' not found in module"]
      cert := none }
  | some fn =>
    if fn.blocks.isEmpty then
      { kernel := kernel
        gridDim := gridDim
        maxIter := 0
        safe := false
        oobProved := false
        drfProved := false
        terminationProved := false
        acyclicCfg := false
        barrierLintLeads := 0
        accessCount := 0
        writeCount := 0
        loopCount := 0
        unresolvedReasons := [s!"kernel '{kernel}' has no body (declaration)"]
        cert := none }
    else
      let acyclic := isAcyclicFuncB fn
      let loopOpt := extractFuncLoopMeasures fn
      let loops := loopOpt.getD []
      let termOk := loopOpt.isSome && loops.all checkLoopTerminatesB
      let maxIter : Nat :=
        if loops.isEmpty then 1
        else loops.foldl (fun acc l => max acc l.maxSteps) 1
      let (accesses, writes, barriers, unresolvedAccesses) :=
        extractIrSafetySpecs m fn bufSizes maxIter
      let lintCount := (AIRLean.Verdict.BarrierLint.leads m kernel).length
      let singleTg : Bool :=
        match m.kernels.find? (·.name == kernel) with
        | some ki =>
          match ki.maxWorkGroupSize with
          | some wg => decide (gridDim ≤ wg)
          | none => false
        | none => false
      let directDrfOk := checkUniversalDrfB gridDim writes
      let useEpoch := !directDrfOk && singleTg && !barriers.isEmpty && (lintCount == 0) &&
        checkEpochDrfB gridDim writes barriers
      let cert : UniversalSafetyCert :=
        { kernel := kernel
          gridDim := gridDim
          maxIter := maxIter
          accesses := accesses
          diffBounds := []
          writes := writes
          barriers := barriers
          useEpochDrf := useEpoch
          loops := loops }
      let oobOk := unresolvedAccesses.isEmpty && checkAllAffineBoundsB gridDim maxIter accesses
      let drfOk := unresolvedAccesses.isEmpty && (directDrfOk || useEpoch)
      let loopReasons := if termOk then [] else ["unresolved CFG cycle without certified ranking measure"]
      let oobReasons := if oobOk || !unresolvedAccesses.isEmpty then [] else ["affine bounds check failed (potential OOB)"]
      let drfReasons := if drfOk || !unresolvedAccesses.isEmpty then [] else ["DRF check failed (potential overlapping cross-thread access)"]
      let allReasons := unresolvedAccesses ++ loopReasons ++ oobReasons ++ drfReasons
      mkSafetyReport kernel gridDim maxIter oobOk drfOk termOk acyclic lintCount allReasons cert

end AIRLean.Prove.UniversalSafety
