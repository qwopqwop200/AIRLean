/-!
# Raytracing Acceleration Structure Ordering, Scratch Aliasing & Custom IFT Verifier
(`AIRLean.Hazard.AccelOrder`)
-/

namespace AIRLean.Hazard.AccelOrder

/-- Metal raytracing acceleration-structure operation kind. -/
inductive AccelOpKind where
  | build | refit | copy | compact | writeSize | traceRay
  deriving Repr, DecidableEq, BEq

/-- Half-open byte range `[offset, offset + size)` inside buffer `bufId`. -/
structure BufRange where
  bufId : Nat
  offset : Nat
  size : Nat
  deriving Repr, DecidableEq, BEq

/-- Whether two scratch buffer ranges overlap by at least one byte. -/
def BufRange.overlaps (a b : BufRange) : Bool :=
  a.bufId == b.bufId && decide (0 < a.size) && decide (0 < b.size) &&
    decide (a.offset < b.offset + b.size) && decide (b.offset < a.offset + a.size)

/-- Custom `MTLIntersectionFunctionTable` slot binding state for a `traceRay` dispatch. -/
structure IftBinding where
  iftId : Nat
  tableSize : Nat
  boundSlots : List Nat
  usedSlots : List Nat
  deriving Repr, DecidableEq, BEq

/-- One acceleration-structure or raytracing event in a command trace. -/
structure AccelEvent where
  id : Nat
  pos : Nat
  encId : Nat
  kind : AccelOpKind
  accelId : Nat
  childBlas : List Nat := []
  scratch? : Option BufRange := none
  sizeBuf? : Option Nat := none
  ift? : Option IftBinding := none
  deriving Repr, DecidableEq, BEq

/-- Raytracing pipeline trace with explicit encoder/op ordering edges. -/
structure AccelTrace where
  events : List AccelEvent
  orderedEncs : List (Nat × Nat) := []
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
      if next.isEmpty then false else encReachGo edges fuel (frontier ++ next) dst

/-- Whether event `a` is ordered before event `b` in `tr`. -/
def isOrderedBefore (tr : AccelTrace) (a b : AccelEvent) : Bool :=
  if a.encId == b.encId then tr.serialEncs.contains a.encId && decide (a.pos < b.pos)
  else encReachGo tr.orderedEncs (tr.orderedEncs.length + 1) [a.encId] b.encId

/-- Whether two events are ordered in either direction. -/
def isOrderedPair (tr : AccelTrace) (a b : AccelEvent) : Bool :=
  isOrderedBefore tr a b || isOrderedBefore tr b a

/-- Producer-consumer dependency between acceleration-structure operations (`prod.pos < cons.pos`). -/
def accelDependsOn (prod cons : AccelEvent) : Option String :=
  let prodWritesAS := match prod.kind with | .build | .refit | .copy | .compact => true | _ => false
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
  else none

/-- Whether an operation writes to a scratch buffer (`build` or `refit`). -/
def usesScratch : AccelOpKind → Bool
  | .build | .refit => true
  | _ => false

private def orderedPairsMap (events : List AccelEvent)
    (f : AccelEvent → AccelEvent → Option AccelFinding) : List AccelFinding :=
  events.flatMap fun a => events.filterMap fun b => if decide (a.pos < b.pos) then f a b else none

def checkMissingFences (tr : AccelTrace) : List AccelFinding :=
  orderedPairsMap tr.events fun prod cons =>
    if !isOrderedBefore tr prod cons then (accelDependsOn prod cons).map (.missingFence prod.id cons.id) else none

def checkScratchOverlaps (tr : AccelTrace) : List AccelFinding :=
  orderedPairsMap tr.events fun e1 e2 =>
    if usesScratch e1.kind && usesScratch e2.kind && !isOrderedPair tr e1 e2 then
      match e1.scratch?, e2.scratch? with
      | some r1, some r2 => if r1.overlaps r2 then some (.scratchOverlap e1.id e2.id r1.bufId) else none
      | _, _ => none
    else none

def checkEventIft (ev : AccelEvent) : List AccelFinding :=
  match ev.ift? with
  | none => []
  | some ift =>
    ift.usedSlots.filterMap fun slot =>
      if slot ≥ ift.tableSize then some (.iftOobSlot ev.id ift.iftId slot ift.tableSize)
      else if !ift.boundSlots.contains slot then some (.iftUnsetSlot ev.id ift.iftId slot)
      else none

def checkAllIft (tr : AccelTrace) : List AccelFinding := tr.events.flatMap checkEventIft

/-- Full acceleration-structure & IFT verification pass. -/
def checkAccelTrace (tr : AccelTrace) : List AccelFinding :=
  checkMissingFences tr ++ checkScratchOverlaps tr ++ checkAllIft tr

/-! ## Soundness Theorems -/

theorem accelOrder_missing_fence_sound (tr : AccelTrace) (prod cons : AccelEvent) (reason : String)
    (hp : prod ∈ tr.events) (hc : cons ∈ tr.events) (hpos : prod.pos < cons.pos)
    (hdep : accelDependsOn prod cons = some reason) (hunord : isOrderedBefore tr prod cons = false) :
    AccelFinding.missingFence prod.id cons.id reason ∈ checkAccelTrace tr := by
  simp only [checkAccelTrace, checkMissingFences, orderedPairsMap, List.mem_append, List.mem_flatMap, List.mem_filterMap]
  exact .inl (.inl ⟨prod, hp, cons, hc, by simp [hpos, hunord, hdep]⟩)

theorem ift_unset_slot_detected (tr : AccelTrace) (ev : AccelEvent) (ift : IftBinding) (slot : Nat)
    (hev : ev ∈ tr.events) (hift : ev.ift? = some ift) (hused : slot ∈ ift.usedSlots)
    (hlt : slot < ift.tableSize) (hnotBound : ift.boundSlots.contains slot = false) :
    AccelFinding.iftUnsetSlot ev.id ift.iftId slot ∈ checkAccelTrace tr := by
  simp only [checkAccelTrace, checkAllIft, checkEventIft, List.mem_append, List.mem_flatMap]
  exact .inr ⟨ev, hev, by rw [hift, List.mem_filterMap]; exact ⟨slot, hused, by rw [hnotBound]; simp [Nat.not_le.mpr hlt]⟩⟩

theorem scratch_overlap_detected (tr : AccelTrace) (e1 e2 : AccelEvent) (r1 r2 : BufRange)
    (h1 : e1 ∈ tr.events) (h2 : e2 ∈ tr.events) (hpos : e1.pos < e2.pos)
    (hs1 : usesScratch e1.kind = true) (hs2 : usesScratch e2.kind = true)
    (hr1 : e1.scratch? = some r1) (hr2 : e2.scratch? = some r2)
    (hov : r1.overlaps r2 = true) (hunord : isOrderedPair tr e1 e2 = false) :
    AccelFinding.scratchOverlap e1.id e2.id r1.bufId ∈ checkAccelTrace tr := by
  simp only [checkAccelTrace, checkScratchOverlaps, orderedPairsMap, List.mem_append, List.mem_flatMap, List.mem_filterMap]
  exact .inl (.inr ⟨e1, h1, e2, h2, by simp [hpos, hs1, hs2, hunord, hr1, hr2, hov]⟩)

end AIRLean.Hazard.AccelOrder
