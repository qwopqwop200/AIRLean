/-!
# Raytracing Acceleration Structure Ordering, Scratch Aliasing & Custom IFT Verifier
(`AIRLean.Hazard.AccelOrder`)

Formally checks Apple Metal raytracing pipelines (`MTLAccelerationStructureCommandEncoder`
and `MTLIntersectionFunctionTable`):

* Models `AccelOpKind` (`build`, `refit`, `copy`, `compact`, `writeSize`, `traceRay`)
  with parent/child BLAS→TLAS dependencies, compaction-size buffer dependencies
  (`writeCompactedAccelerationStructureSize:` → `copyAndCompactAccelerationStructure:`),
  scratch buffer byte ranges, and `MTLIntersectionFunctionTable` slot bindings.
* Detects missing fences/barriers/ordering between dependent acceleration-structure operations
  (`missingFence`), concurrent scratch-buffer byte overlap (`scratchOverlap`), and unset or
  out-of-bounds custom intersection function table slots (`iftUnsetSlot`, `iftOobSlot`).
* Keeps hardware ray-hit outcomes approximate (Zero-FP: never speculates on ray hit geometry).
-/

namespace AIRLean.Hazard.AccelOrder

/-- Metal raytracing acceleration-structure operation kind. -/
inductive AccelOpKind where
  | build
  | refit
  | copy
  | compact
  | writeSize
  | traceRay
  deriving Repr, DecidableEq, BEq

/-- Half-open byte range `[offset, offset + size)` inside buffer `bufId`. -/
structure BufRange where
  bufId : Nat
  offset : Nat
  size : Nat
  deriving Repr, DecidableEq, BEq

/-- Whether two scratch buffer ranges overlap by at least one byte. -/
def BufRange.overlaps (a b : BufRange) : Bool :=
  a.bufId == b.bufId &&
  decide (0 < a.size) &&
  decide (0 < b.size) &&
  decide (a.offset < b.offset + b.size) &&
  decide (b.offset < a.offset + a.size)

/-- Custom `MTLIntersectionFunctionTable` slot binding state for a `traceRay` dispatch. -/
structure IftBinding where
  iftId : Nat
  tableSize : Nat
  /-- Slot indices populated via `setFunction:atIndex:` or `setOpaqueTriangleIntersectionFunctionWithSignature:atIndex:`. -/
  boundSlots : List Nat
  /-- Slot indices statically or dynamically referenced by the raytracing pipeline / SBT. -/
  usedSlots : List Nat
  deriving Repr, DecidableEq, BEq

/-- One acceleration-structure or raytracing event in a command trace. -/
structure AccelEvent where
  id : Nat
  pos : Nat
  encId : Nat
  kind : AccelOpKind
  /-- Target acceleration structure handle (BLAS or TLAS). -/
  accelId : Nat
  /-- Child BLAS handles referenced by a TLAS `build`/`refit` or `traceRay`. -/
  childBlas : List Nat := []
  /-- Scratch buffer range used by `build` or `refit`. -/
  scratch? : Option BufRange := none
  /-- Size-query buffer written by `writeSize` (`writeCompactedAccelerationStructureSize:`)
  and consumed by `compact` (`copyAndCompactAccelerationStructure:`). -/
  sizeBuf? : Option Nat := none
  /-- Optional custom intersection function table bound for `traceRay`. -/
  ift? : Option IftBinding := none
  deriving Repr, DecidableEq, BEq

/-- Raytracing pipeline trace with explicit encoder/op ordering edges (fences, events, serial encoders). -/
structure AccelTrace where
  events : List AccelEvent
  /-- Explicit ordered encoder pairs `(srcEnc, dstEnc)` established by fences/events/serial queues. -/
  orderedEncs : List (Nat × Nat) := []
  /-- Encoders that execute commands serially in call order (`MTLDispatchTypeSerial` / AS encoder). -/
  serialEncs : List Nat := []
  deriving Repr, DecidableEq

/-- Findings emitted by the acceleration-structure & IFT verifier. -/
inductive AccelFinding where
  | missingFence (prodId consId : Nat) (reason : String)
  | scratchOverlap (op1Id op2Id bufId : Nat)
  | iftUnsetSlot (opId iftId slot : Nat)
  | iftOobSlot (opId iftId slot tableSize : Nat)
  deriving Repr, DecidableEq, BEq

/-- Bounded reachability over encoder ordering edges. -/
def encReachGo (edges : List (Nat × Nat)) : Nat → List Nat → Nat → Bool
  | 0, _, _ => false
  | fuel + 1, frontier, dst =>
    if frontier.contains dst then true
    else
      let next := edges.filterMap fun (s, d) =>
        if frontier.contains s && !frontier.contains d then some d else none
      if next.isEmpty then false
      else encReachGo edges fuel (frontier ++ next) dst

/-- Whether event `a` is ordered before event `b` in `tr`. -/
def isOrderedBefore (tr : AccelTrace) (a b : AccelEvent) : Bool :=
  if a.encId == b.encId then
    tr.serialEncs.contains a.encId && decide (a.pos < b.pos)
  else
    encReachGo tr.orderedEncs (tr.orderedEncs.length + 1) [a.encId] b.encId

/-- Whether two events are ordered in either direction. -/
def isOrderedPair (tr : AccelTrace) (a b : AccelEvent) : Bool :=
  isOrderedBefore tr a b || isOrderedBefore tr b a

/-- Producer-consumer dependency between acceleration-structure operations (`prod.pos < cons.pos`).
Covers:
* BLAS `build`/`refit`/`copy`/`compact` → TLAS `build`/`refit` or `traceRay` citing that child BLAS;
* AS `build`/`refit`/`copy`/`compact` → `traceRay`/`copy`/`compact`/`writeSize` on the same AS;
* `writeSize` → `compact` sharing a compaction-size buffer. -/
def accelDependsOn (prod cons : AccelEvent) : Option String :=
  let prodWritesAS :=
    match prod.kind with
    | .build | .refit | .copy | .compact => true
    | .writeSize | .traceRay => false
  if prodWritesAS && cons.childBlas.contains prod.accelId &&
      (cons.kind == .build || cons.kind == .refit || cons.kind == .traceRay) then
    some "BLAS build/refit -> TLAS/traceRay missing fence"
  else if prodWritesAS && prod.accelId == cons.accelId &&
      (cons.kind == .traceRay || cons.kind == .copy || cons.kind == .compact ||
       cons.kind == .writeSize || cons.kind == .refit) then
    some "acceleration structure producer -> consumer missing fence"
  else if prod.kind == .writeSize && cons.kind == .compact &&
      prod.sizeBuf?.isSome && prod.sizeBuf? == cons.sizeBuf? then
    some "writeCompactedAccelerationStructureSize -> compact missing fence"
  else
    none

/-- Whether an operation writes to a scratch buffer (`build` or `refit`). -/
def usesScratch (k : AccelOpKind) : Bool :=
  match k with
  | .build | .refit => true
  | _ => false

/-- Check missing fences between all dependent producer/consumer pairs (`prod.pos < cons.pos`). -/
def checkMissingFences (tr : AccelTrace) : List AccelFinding :=
  tr.events.flatMap fun prod =>
    tr.events.filterMap fun cons =>
      if decide (prod.pos < cons.pos) && !isOrderedBefore tr prod cons then
        match accelDependsOn prod cons with
        | some reason => some (.missingFence prod.id cons.id reason)
        | none => none
      else none

/-- Check unordered scratch-buffer aliasing between `build`/`refit` operations. -/
def checkScratchOverlaps (tr : AccelTrace) : List AccelFinding :=
  tr.events.flatMap fun e1 =>
    tr.events.filterMap fun e2 =>
      if decide (e1.pos < e2.pos) && usesScratch e1.kind && usesScratch e2.kind &&
         !isOrderedPair tr e1 e2 then
        match e1.scratch?, e2.scratch? with
        | some r1, some r2 =>
          if r1.overlaps r2 then some (.scratchOverlap e1.id e2.id r1.bufId)
          else none
        | _, _ => none
      else none

/-- Check custom `MTLIntersectionFunctionTable` slot bindings on an event. -/
def checkEventIft (ev : AccelEvent) : List AccelFinding :=
  match ev.ift? with
  | none => []
  | some ift =>
    ift.usedSlots.filterMap fun slot =>
      if slot ≥ ift.tableSize then
        some (.iftOobSlot ev.id ift.iftId slot ift.tableSize)
      else if !ift.boundSlots.contains slot then
        some (.iftUnsetSlot ev.id ift.iftId slot)
      else
        none

/-- Check all IFT slot bindings across the trace. -/
def checkAllIft (tr : AccelTrace) : List AccelFinding :=
  tr.events.flatMap checkEventIft

/-- Full acceleration-structure & IFT verification pass. -/
def checkAccelTrace (tr : AccelTrace) : List AccelFinding :=
  checkMissingFences tr ++ checkScratchOverlaps tr ++ checkAllIft tr

/-! ## Soundness Theorems -/

/-- **Missing fence soundness**: whenever a producer and consumer in `tr.events` have a
dependency (`accelDependsOn prod cons = some reason`) with `prod.pos < cons.pos` and no
ordering edge (`isOrderedBefore tr prod cons = false`), `checkAccelTrace` reports `missingFence`. -/
theorem accelOrder_missing_fence_sound
    (tr : AccelTrace) (prod cons : AccelEvent) (reason : String)
    (hp : prod ∈ tr.events) (hc : cons ∈ tr.events)
    (hpos : prod.pos < cons.pos)
    (hdep : accelDependsOn prod cons = some reason)
    (hunord : isOrderedBefore tr prod cons = false) :
    AccelFinding.missingFence prod.id cons.id reason ∈ checkAccelTrace tr := by
  unfold checkAccelTrace
  apply List.mem_append_left
  apply List.mem_append_left
  unfold checkMissingFences
  rw [List.mem_flatMap]
  refine ⟨prod, hp, ?_⟩
  rw [List.mem_filterMap]
  refine ⟨cons, hc, ?_⟩
  simp [hpos, hunord, hdep]

/-- **Unset IFT slot detection**: any `usedSlots` entry within bounds (`slot < tableSize`) that
was never bound in `boundSlots` is reported as `iftUnsetSlot`. -/
theorem ift_unset_slot_detected
    (tr : AccelTrace) (ev : AccelEvent) (ift : IftBinding) (slot : Nat)
    (hev : ev ∈ tr.events) (hift : ev.ift? = some ift)
    (hused : slot ∈ ift.usedSlots) (hlt : slot < ift.tableSize)
    (hnotBound : ift.boundSlots.contains slot = false) :
    AccelFinding.iftUnsetSlot ev.id ift.iftId slot ∈ checkAccelTrace tr := by
  have hnotge : ¬ (slot ≥ ift.tableSize) := Nat.not_le.mpr hlt
  unfold checkAccelTrace
  apply List.mem_append_right
  unfold checkAllIft
  rw [List.mem_flatMap]
  refine ⟨ev, hev, ?_⟩
  unfold checkEventIft
  rw [hift]
  rw [List.mem_filterMap]
  refine ⟨slot, hused, ?_⟩
  have hnotMem : slot ∉ ift.boundSlots := by
    simpa [List.contains_iff_mem] using hnotBound
  simp [hnotge, hnotMem]

/-- **Scratch overlap detection**: any two unordered `build`/`refit` events (`e1.pos < e2.pos`)
with overlapping scratch ranges `r1.overlaps r2 = true` are reported as `scratchOverlap`. -/
theorem scratch_overlap_detected
    (tr : AccelTrace) (e1 e2 : AccelEvent) (r1 r2 : BufRange)
    (h1 : e1 ∈ tr.events) (h2 : e2 ∈ tr.events)
    (hpos : e1.pos < e2.pos)
    (hs1 : usesScratch e1.kind = true) (hs2 : usesScratch e2.kind = true)
    (hr1 : e1.scratch? = some r1) (hr2 : e2.scratch? = some r2)
    (hov : r1.overlaps r2 = true)
    (hunord : isOrderedPair tr e1 e2 = false) :
    AccelFinding.scratchOverlap e1.id e2.id r1.bufId ∈ checkAccelTrace tr := by
  unfold checkAccelTrace
  apply List.mem_append_left
  apply List.mem_append_right
  unfold checkScratchOverlaps
  rw [List.mem_flatMap]
  refine ⟨e1, h1, ?_⟩
  rw [List.mem_filterMap]
  refine ⟨e2, h2, ?_⟩
  simp [hpos, hs1, hs2, hunord, hr1, hr2, hov]

end AIRLean.Hazard.AccelOrder
