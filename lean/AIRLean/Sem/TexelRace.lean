/-!
# Texel-Exact Access Sets & Ping-Pong `MTLTexture` Race Verifier (`AIRLean.Sem.TexelRace`)

Models exact `(texId, mip, slice, x, y, z)` texel reads, writes, and read-writes across
intra-pass threads and inter-pass ping-pong texture pipelines:

* Distinguishes `MTLBarrierScopeBuffers` (`buffersOnly`) from `MTLBarrierScopeTextures`
  (`textures` / `all`): buffer-only barriers **do not** order texture accesses.
* Detects intra-pass and inter-pass RAW, WAR, and WAW texel hazards while preserving
  Zero-FP for disjoint texel coordinates (`texelRace_disjoint_coords_safe`) and properly
  synchronized texture barriers (`texelRace_barrierScope_sound`).
-/

namespace AIRLean.Sem.TexelRace

/-- Exact 6-tuple texel coordinate `(texId, mip, slice, x, y, z)`. -/
structure TexelLoc where
  texId : Nat
  mip : Nat := 0
  slice : Nat := 0
  x : Nat := 0
  y : Nat := 0
  z : Nat := 0
  deriving Repr, DecidableEq, Inhabited

/-- Kind of texel access. -/
inductive TexAccessKind where
  | read
  | write
  | readWrite
  deriving Repr, DecidableEq, BEq

def TexAccessKind.isWrite : TexAccessKind → Bool
  | .read => false
  | .write => true
  | .readWrite => true

def TexAccessKind.isRead : TexAccessKind → Bool
  | .read => true
  | .write => false
  | .readWrite => true

/-- Scope of a Metal intra-pass memory barrier (`MTLBarrierScope`). -/
inductive TexBarrierScope where
  | none
  | buffersOnly
  | textures
  | all
  deriving Repr, DecidableEq, BEq

/-- Whether a barrier scope includes `MTLBarrierScopeTextures`. -/
def TexBarrierScope.coversTextures : TexBarrierScope → Bool
  | .none => false
  | .buffersOnly => false
  | .textures => true
  | .all => true

/-- A recorded or simulated texel access event. -/
structure TexelEvent where
  pos : Nat
  passId : Nat
  threadId : Nat
  loc : TexelLoc
  kind : TexAccessKind
  exact : Bool := true
  deriving Repr, DecidableEq, BEq

/-- An intra-pass barrier event (`memoryBarrierWithScope:` or `memoryBarrierWithResources:`). -/
structure TexBarrierEv where
  pos : Nat
  passId : Nat
  scope : TexBarrierScope
  /-- Non-empty for resource-scoped `memoryBarrierWithResources:` covering these `texId`s. -/
  texIds : List Nat := []
  deriving Repr, DecidableEq, BEq

/-- Explicit inter-pass ordering edge (fence, event, or serial encoder/queue order). -/
structure PassEdge where
  srcPass : Nat
  dstPass : Nat
  deriving Repr, DecidableEq, BEq

/-- Complete texel access trace across one or more passes. -/
structure TexelTrace where
  events : List TexelEvent
  barriers : List TexBarrierEv := []
  passEdges : List PassEdge := []
  deriving Repr, DecidableEq

/-- Kind of texel data hazard. -/
inductive TexHazardKind where
  | raw
  | war
  | waw
  deriving Repr, DecidableEq, BEq

/-- A detected texel race finding. -/
structure TexelRaceFinding where
  pos1 : Nat
  pos2 : Nat
  pass1 : Nat
  pass2 : Nat
  loc : TexelLoc
  hazard : TexHazardKind
  deriving Repr, DecidableEq, BEq

/-- Whether barrier `b` orders texel event `e1` before `e2` within the same pass.
A `buffersOnly` barrier with no explicit texture resource list NEVER covers textures. -/
def barrierOrders (b : TexBarrierEv) (e1 e2 : TexelEvent) : Bool :=
  b.passId == e1.passId &&
  e1.passId == e2.passId &&
  decide (e1.pos < b.pos) &&
  decide (b.pos < e2.pos) &&
  (b.scope.coversTextures || b.texIds.contains e1.loc.texId)

/-- Bounded reachability over inter-pass ordering edges (fuel = `edges.length + 1`). -/
def passReachableGo (edges : List PassEdge) : Nat → List Nat → Nat → Bool
  | 0, _, _ => false
  | fuel + 1, frontier, dst =>
    if frontier.contains dst then true
    else
      let next := edges.filterMap fun ed =>
        if frontier.contains ed.srcPass && !frontier.contains ed.dstPass then some ed.dstPass
        else none
      if next.isEmpty then false
      else passReachableGo edges fuel (frontier ++ next) dst

/-- Whether pass `src` is explicitly ordered before pass `dst` via `passEdges`. -/
def passOrdered (edges : List PassEdge) (src dst : Nat) : Bool :=
  src != dst && passReachableGo edges (edges.length + 1) [src] dst

/-- Whether two texel events `e1` and `e2` are ordered (same thread in same pass, intervening
texture-covering barrier in same pass, or explicit inter-pass fence/order edge). -/
def eventsOrdered (tr : TexelTrace) (e1 e2 : TexelEvent) : Bool :=
  if e1.passId == e2.passId then
    e1.threadId == e2.threadId ||
    tr.barriers.any (fun b => barrierOrders b e1 e2 || barrierOrders b e2 e1)
  else
    passOrdered tr.passEdges e1.passId e2.passId ||
    passOrdered tr.passEdges e2.passId e1.passId

/-- Classify the hazard kind between two conflicting accesses (`e1` earlier by `pos`). -/
def classifyHazard (k1 k2 : TexAccessKind) : Option TexHazardKind :=
  if k1.isWrite && k2.isWrite then some .waw
  else if k1.isWrite && k2.isRead then some .raw
  else if k1.isRead && k2.isWrite then some .war
  else none

/-- Whether `(e1, e2)` constitutes an unsynchronized texel race in `tr`. -/
def isHazardPair (tr : TexelTrace) (e1 e2 : TexelEvent) : Bool :=
  e1.loc == e2.loc &&
  (e1.kind.isWrite || e2.kind.isWrite) &&
  !eventsOrdered tr e1 e2

/-- Check all ordered pairs `(e1, e2)` (`e1.pos < e2.pos`) in `tr` for unsynchronized texel races. -/
def checkTexelRaces (tr : TexelTrace) : List TexelRaceFinding :=
  tr.events.flatMap fun e1 =>
    tr.events.filterMap fun e2 =>
      if decide (e1.pos < e2.pos) && isHazardPair tr e1 e2 then
        match classifyHazard e1.kind e2.kind with
        | some hz =>
          some { pos1 := e1.pos, pos2 := e2.pos, pass1 := e1.passId, pass2 := e2.passId,
                 loc := e1.loc, hazard := hz }
        | none => none
      else none

/-! ## Soundness & Zero-FP Theorems -/

/-- **Zero-FP disjoint coordinates**: two accesses targeting distinct `(texId, mip, slice, x, y, z)`
coordinates never form a texel hazard pair. -/
theorem texelRace_disjoint_coords_safe (tr : TexelTrace) (e1 e2 : TexelEvent)
    (hne : e1.loc ≠ e2.loc) :
    isHazardPair tr e1 e2 = false := by
  have hbeq : (e1.loc == e2.loc) = false := beq_false_of_ne hne
  simp [isHazardPair, hbeq]

/-- **Barrier scope soundness**:
1. A barrier with `MTLBarrierScopeTextures` (or `all`) strictly between same-pass events
   `e1` and `e2` eliminates any texel hazard between them.
2. A `buffersOnly` barrier with no explicit texture resource list (`texIds = []`) NEVER
   covers textures and therefore never orders `e1` and `e2`. -/
theorem texelRace_barrierScope_sound :
    (∀ (tr : TexelTrace) (e1 e2 : TexelEvent) (b : TexBarrierEv),
      b ∈ tr.barriers →
      b.passId = e1.passId →
      e1.passId = e2.passId →
      e1.pos < b.pos →
      b.pos < e2.pos →
      b.scope.coversTextures = true →
      isHazardPair tr e1 e2 = false) ∧
    (∀ (b : TexBarrierEv) (e1 e2 : TexelEvent),
      b.scope = .buffersOnly →
      b.texIds = [] →
      barrierOrders b e1 e2 = false) := by
  constructor
  · intro tr e1 e2 b hb hbp he12 h1b hb2 hcov
    have hbo : barrierOrders b e1 e2 = true := by
      simp [barrierOrders, hbp, he12, h1b, hb2, hcov]
    have hany : tr.barriers.any (fun br => barrierOrders br e1 e2 || barrierOrders br e2 e1) = true := by
      rw [List.any_eq_true]
      exact ⟨b, hb, by simp [hbo]⟩
    have hord : eventsOrdered tr e1 e2 = true := by
      simp [eventsOrdered, he12, hany]
    simp [isHazardPair, hord]
  · intro b e1 e2 hbuf hnil
    simp [barrierOrders, hbuf, hnil, TexBarrierScope.coversTextures]

/-- An unsynchronized pair of conflicting events (`e1.pos < e2.pos`, same `loc`, one writes,
not ordered) is always reported by `checkTexelRaces`. -/
theorem texelRace_unsync_detected (tr : TexelTrace) (e1 e2 : TexelEvent) (hz : TexHazardKind)
    (h1 : e1 ∈ tr.events) (h2 : e2 ∈ tr.events) (hpos : e1.pos < e2.pos)
    (hloc : e1.loc = e2.loc) (hcls : classifyHazard e1.kind e2.kind = some hz)
    (hunord : eventsOrdered tr e1 e2 = false) :
    { pos1 := e1.pos, pos2 := e2.pos, pass1 := e1.passId, pass2 := e2.passId,
      loc := e1.loc, hazard := hz } ∈ checkTexelRaces tr := by
  have hw : (e1.kind.isWrite || e2.kind.isWrite) = true := by
    cases hk1 : e1.kind <;> cases hk2 : e2.kind <;>
      simp [classifyHazard, TexAccessKind.isWrite, TexAccessKind.isRead, hk1, hk2] at hcls ⊢
  have hhp : isHazardPair tr e1 e2 = true := by
    simp [isHazardPair, hloc, hw, hunord]
  unfold checkTexelRaces
  rw [List.mem_flatMap]
  refine ⟨e1, h1, ?_⟩
  rw [List.mem_filterMap]
  refine ⟨e2, h2, ?_⟩
  simp [hpos, hhp, hcls]

end AIRLean.Sem.TexelRace
