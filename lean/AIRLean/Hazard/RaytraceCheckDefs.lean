/-!
# Metal Raytracing Hazard Checks — runtime definitions

Lightweight pure deterministic specifications for Metal raytracing hazards:
1. Acceleration-structure scratch buffer overlap races (`rt-scratch-race`)
2. Unsynchronized BLAS/TLAS build/copy/compact-to-build and build-to-dispatch hazards
   (`rt-blas-tlas-hazard`)
3. Out-of-bounds intersection function table (IFT) slot accesses (`rt-ift-slot-oob`)

Proof obligations live in `AIRLean.Hazard.RaytraceCheck`.
-/

namespace AIRLean.Hazard.RaytraceCheck

/-- Recorded acceleration-structure operation (build, refit, copy, or compact).
`accelUntracked` and `scratchUntracked` track the hazard-tracking mode of the acceleration
structure and scratch buffer independently so an untracked accel never triggers a false
scratch race and an untracked scratch buffer never triggers a false BLAS/TLAS hazard. -/
structure AccelOpInfo where
  n : Nat
  cb : Nat
  enc : Nat
  op : String
  accelUid : Nat
  srcUid : Nat := 0
  scratchUid : Nat := 0
  scratchOff : Nat := 0
  scratchLen : Nat := 0
  refUids : List Nat := []
  accelUntracked : Bool := false
  scratchUntracked : Bool := false
  deriving Repr, DecidableEq, Inhabited

/-- Recorded intersection function table (IFT) capacity and populated slots. -/
structure IftInfo where
  uid : Nat
  capacity : Nat
  setSlots : List Nat := []
  deriving Repr, DecidableEq, Inhabited

/-- Recorded dispatch access to an intersection function table slot. -/
structure IftAccessInfo where
  n : Nat
  cb : Nat := 0
  enc : Nat := 0
  seq : Option Nat := none
  kernel : String := ""
  iftUid : Nat
  slot : Nat
  deriving Repr, DecidableEq, Inhabited

/-- Recorded compute/render dispatch reading one or more acceleration structures. -/
structure RtDispatchRead where
  n : Nat
  cb : Nat
  enc : Nat
  seq : Option Nat := none
  kernel : String := ""
  accelUids : List Nat := []
  untrackedUids : List Nat := []
  deriving Repr, DecidableEq, Inhabited

/-- Recorded synchronization edge (fence, `MTLEvent`, or intra-encoder memory barrier) within a
command buffer.
- Cross-encoder fence / `MTLEvent` edges have `fromEnc ≠ toEnc`.
- Intra-encoder memory barriers have `fromEnc = toEnc`, `n` = barrier op index, and
  `scopeBuffers = true` iff the barrier covers `MTLBarrierScopeBuffers`. -/
structure RtSyncEdge where
  cb : Nat
  fromEnc : Nat
  toEnc : Nat
  n : Nat := 0
  scopeBuffers : Bool := true
  deriving Repr, DecidableEq, Inhabited

/-- Finding emitted by the raytracing hazard checker. -/
structure RtFinding where
  kind : String
  rule : String
  cb : Nat
  enc : Nat
  opN : Nat
  otherN : Nat := 0
  seq : Option Nat := none
  kernel : String := ""
  resourceUid : Nat
  message : String
  deriving Repr, DecidableEq, Inhabited

/-- Structural deduplication for encoder ID lists, preserving first-seen order. -/
def dedupNatsAux (seen : List Nat) : List Nat → List Nat
  | [] => []
  | u :: rest =>
    if seen.contains u then dedupNatsAux seen rest
    else u :: dedupNatsAux (u :: seen) rest

def dedupNats (xs : List Nat) : List Nat :=
  dedupNatsAux [] xs

/-- True iff two non-empty half-open byte ranges `[o1, o1 + l1)` and `[o2, o2 + l2)` overlap. -/
def rangesOverlap (o1 l1 o2 l2 : Nat) : Bool :=
  l1 > 0 && l2 > 0 && o1 < o2 + l2 && o2 < o1 + l1

/-- Expand reachable encoders by one hop along cross-encoder fence/`MTLEvent` edges in `cb`. -/
def rtSyncStep (syncs : List RtSyncEdge) (cb : Nat) (reached : List Nat) : List Nat :=
  syncs.foldl (fun acc s =>
    if s.cb == cb && s.fromEnc != s.toEnc && acc.contains s.fromEnc && !acc.contains s.toEnc then
      s.toEnc :: acc
    else acc) reached

/-- Fuel-bounded transitive closure over cross-encoder `RtSyncEdge` edges in `cb` (zero `partial def`). -/
def rtSyncReachLoop (syncs : List RtSyncEdge) (cb : Nat) : Nat → List Nat → List Nat
  | 0, reached => reached
  | fuel + 1, reached =>
    let next := rtSyncStep syncs cb reached
    if next.length == reached.length then next
    else rtSyncReachLoop syncs cb fuel next

/-- True iff encoder `e2` is transitively reachable from `e1` via one or more cross-encoder
fence or `MTLEvent` edges in `cb`. -/
def hasCrossEncSync (syncs : List RtSyncEdge) (cb e1 e2 : Nat) : Bool :=
  let first := dedupNats (syncs.filterMap fun s =>
    if s.cb == cb && s.fromEnc != s.toEnc && s.fromEnc == e1 then some s.toEnc else none)
  if first.isEmpty then false
  else (rtSyncReachLoop syncs cb (syncs.length + 1) first).contains e2

/-- True iff a buffer-scoped intra-encoder memory barrier in encoder `enc` of `cb` lies strictly
between ops `n1` and `n2`. -/
def hasIntraEncBarrier (syncs : List RtSyncEdge) (cb enc n1 n2 : Nat) : Bool :=
  syncs.any fun s =>
    s.cb == cb && s.fromEnc == enc && s.toEnc == enc && s.scopeBuffers &&
      n1 < s.n && s.n < n2

/-- True iff `syncs` synchronizes `(e1, n1)` before `(e2, n2)` in command buffer `cb`:
- for `e1 == e2`: only via a buffer-scoped intra-encoder barrier strictly between `n1` and `n2`;
- for `e1 != e2`: via transitive reachability over cross-encoder fence / `MTLEvent` edges. -/
def hasSync (syncs : List RtSyncEdge) (cb e1 e2 n1 n2 : Nat) : Bool :=
  if e1 == e2 then hasIntraEncBarrier syncs cb e1 n1 n2
  else hasCrossEncSync syncs cb e1 e2

/-- True iff two acceleration-structure ops in the same command buffer race on an
overlapping untracked scratch buffer range without an intervening synchronization edge. -/
def isScratchRace (syncs : List RtSyncEdge) (a b : AccelOpInfo) : Bool :=
  a.cb == b.cb && a.n < b.n && a.scratchUid != 0 && a.scratchUid == b.scratchUid &&
    (a.scratchUntracked || b.scratchUntracked) &&
    rangesOverlap a.scratchOff a.scratchLen b.scratchOff b.scratchLen &&
    !hasSync syncs a.cb a.enc b.enc a.n b.n

/-- True iff a later op references an earlier op's untracked acceleration structure (either in
`refUids` for TLAS builds or as `srcUid` for copy/compact) across encoders without synchronization. -/
def isBlasTlasHazard (syncs : List RtSyncEdge) (blas tlas : AccelOpInfo) : Bool :=
  blas.cb == tlas.cb && blas.n < tlas.n && blas.accelUid != 0 &&
    (tlas.refUids.contains blas.accelUid || tlas.srcUid == blas.accelUid) &&
    blas.accelUntracked &&
    blas.enc != tlas.enc &&
    !hasSync syncs blas.cb blas.enc tlas.enc blas.n tlas.n

/-- True iff a dispatch reads an acceleration structure produced by an earlier op across
encoders without synchronization when at least one side marks that acceleration structure untracked. -/
def isBlasDispatchHazard (syncs : List RtSyncEdge) (op : AccelOpInfo) (d : RtDispatchRead) : Bool :=
  op.cb == d.cb && op.n < d.n && op.accelUid != 0 &&
    d.accelUids.contains op.accelUid &&
    (op.accelUntracked || d.untrackedUids.contains op.accelUid) &&
    op.enc != d.enc &&
    !hasSync syncs op.cb op.enc d.enc op.n d.n

/-- True iff an IFT slot access with a non-zero table UID targets an index at or past the table's
capacity. -/
def isIftSlotOob (ifts : List IftInfo) (acc : IftAccessInfo) : Bool :=
  acc.iftUid != 0 &&
    ifts.any fun t => t.uid == acc.iftUid && acc.slot >= t.capacity

/-- Construct a scratch-buffer race finding for ops `a` and `b`. -/
def mkScratchRaceFinding (a b : AccelOpInfo) : RtFinding :=
  { kind := "rt-scratch-race"
    rule := "rt-scratch-race"
    cb := b.cb
    enc := b.enc
    opN := b.n
    otherN := a.n
    resourceUid := b.scratchUid
    message :=
      s!"Acceleration structure ops #{a.n} ({a.op}) and #{b.n} ({b.op}) share overlapping scratch buffer {b.scratchUid} without synchronization" }

/-- Construct a BLAS-to-TLAS (or copy/compact) hazard finding. -/
def mkBlasTlasFinding (blas tlas : AccelOpInfo) : RtFinding :=
  { kind := "rt-blas-tlas-hazard"
    rule := "rt-blas-tlas-hazard"
    cb := tlas.cb
    enc := tlas.enc
    opN := tlas.n
    otherN := blas.n
    resourceUid := blas.accelUid
    message :=
      s!"Acceleration structure op #{tlas.n} ({tlas.op}) references accel {blas.accelUid} from op #{blas.n} ({blas.op}) across encoders without synchronization" }

/-- Construct an accel-op-to-dispatch hazard finding. -/
def mkBlasDispatchFinding (op : AccelOpInfo) (d : RtDispatchRead) : RtFinding :=
  { kind := "rt-blas-tlas-hazard"
    rule := "rt-blas-tlas-hazard"
    cb := d.cb
    enc := d.enc
    opN := d.n
    otherN := op.n
    seq := d.seq
    kernel := d.kernel
    resourceUid := op.accelUid
    message :=
      s!"Dispatch #{d.n} ({d.kernel}) reads accel {op.accelUid} from op #{op.n} ({op.op}) across encoders without synchronization" }

/-- Construct an out-of-bounds IFT slot access finding. -/
def mkIftSlotOobFinding (acc : IftAccessInfo) : RtFinding :=
  { kind := "rt-ift-slot-oob"
    rule := "rt-ift-slot-oob"
    cb := acc.cb
    enc := acc.enc
    opN := acc.n
    seq := acc.seq
    kernel := acc.kernel
    resourceUid := acc.iftUid
    message :=
      s!"Intersection function table {acc.iftUid} slot {acc.slot} is out of bounds" }

/-- Collect all scratch-buffer race findings among `ops`. -/
def checkScratchRaces (ops : List AccelOpInfo) (syncs : List RtSyncEdge) : List RtFinding :=
  ops.flatMap fun a =>
    ops.filterMap fun b =>
      if isScratchRace syncs a b then some (mkScratchRaceFinding a b) else none

/-- Collect all BLAS-to-TLAS / copy / compact cross-encoder hazard findings among `ops`. -/
def checkBlasTlasHazards (ops : List AccelOpInfo) (syncs : List RtSyncEdge) : List RtFinding :=
  ops.flatMap fun blas =>
    ops.filterMap fun tlas =>
      if isBlasTlasHazard syncs blas tlas then some (mkBlasTlasFinding blas tlas) else none

/-- Collect all accel-op-to-dispatch cross-encoder hazard findings. -/
def checkBlasDispatchHazards (ops : List AccelOpInfo) (reads : List RtDispatchRead)
    (syncs : List RtSyncEdge) : List RtFinding :=
  ops.flatMap fun op =>
    reads.filterMap fun d =>
      if isBlasDispatchHazard syncs op d then some (mkBlasDispatchFinding op d) else none

/-- Collect all out-of-bounds intersection function table slot findings. -/
def checkIftSlotOobs (ifts : List IftInfo) (iftAccs : List IftAccessInfo) : List RtFinding :=
  iftAccs.filterMap fun acc =>
    if isIftSlotOob ifts acc then some (mkIftSlotOobFinding acc) else none

/-- Top-level deterministic Metal raytracing hazard checker. -/
def checkRaytrace (ops : List AccelOpInfo) (reads : List RtDispatchRead)
    (ifts : List IftInfo) (iftAccs : List IftAccessInfo) (syncs : List RtSyncEdge) : List RtFinding :=
  checkScratchRaces ops syncs ++
  checkBlasTlasHazards ops syncs ++
  checkBlasDispatchHazards ops reads syncs ++
  checkIftSlotOobs ifts iftAccs

end AIRLean.Hazard.RaytraceCheck
